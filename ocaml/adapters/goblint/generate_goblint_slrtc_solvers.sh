#!/bin/sh
set -eu

directory=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ocaml_output=${1:-"$directory/../.."}
rank_worklist_source="$directory/../../runtime/rank_worklist_bitmap.ml"
simple_template="$directory/goblint_slrtc_simple.ml.in"
restarting_template="$directory/goblint_slrtc_restarting.ml.in"
control="$ocaml_output/extracted/GoblintControl.ml"
discovery_order="$directory/goblint_discovery_order.ml.inc"
trace_support="$directory/goblint_trace.ml.inc"
update_source="$directory/goblint_slrtc_update.ml"
output_directory="$ocaml_output/adapters/goblint/generated"

mkdir -p "$output_directory"

generate_solver () {
  source_template=$1
  variant=$2
  output=$3
  temporary="$output.tmp"
  adapter="ocaml/adapters/goblint/$(basename "$source_template")"

  {
    echo '(* GENERATED FILE. DO NOT EDIT.'
    echo '   Control: rocq/extraction/GoblintControl.v'
    echo "   Variant: $variant"
    echo '   Rank worklist: bitmap'
    echo "   Adapter: $adapter"
    echo '   Regenerate with: make goblint-solvers *)'
    awk -v control="$control" \
        -v discovery_order="$discovery_order" \
        -v trace_support="$trace_support" \
        -v rank_worklist="$rank_worklist_source" \
        -v variant="$variant" '
      $0 == "(* @@CONTROL@@ *)" {
        print "module Control = struct"
        while ((getline line < control) > 0) {
          if (line ~ /^let (eval_rhs0|solve_one0|solve_loop_fuel0|solve_seeds_with_fuel0) /)
            sub(/0 /, " ", line)
          if (line ~ /^let (eval_rhs|solve_one|solve_all|solve_seeds_with_fuel) /)
            sub(/^let /, "let[@inline always] ", line)
          if (line == "")
            print ""
          else
            print "  " line
        }
        close(control)
        print "end"
        next
      }
      $0 == "    (* @@DISCOVERY_ORDER@@ *)" {
        while ((getline line < discovery_order) > 0) {
          if (line == "    (* @@RANK_WORKLIST@@ *)") {
            print "    module RankQueue = struct"
            while ((getline queue_line < rank_worklist) > 0) {
              if (queue_line == "") print ""; else print "      " queue_line
            }
            close(rank_worklist)
            print "    end"
          } else
            print line
        }
        close(discovery_order)
        next
      }
      $0 == "    (* @@TRACE@@ *)" {
        print "    let trace_supported = true"
        print "    let trace_algorithm = \"" variant "\""
        print "    let trace_control = \"extracted\""
        print ""
        while ((getline line < trace_support) > 0)
          print line
        close(trace_support)
        next
      }
      { print }
    ' "$source_template"
  } > "$temporary"
  mv "$temporary" "$output"
}

for source in "$simple_template" "$restarting_template" \
  "$control" \
  "$discovery_order" "$trace_support" "$update_source" \
  "$rank_worklist_source"
do
  if [ ! -f "$source" ]; then
    echo "missing generation input: $source" >&2
    exit 1
  fi
done

for source_template in "$simple_template" "$restarting_template"
do
  if [ "$(grep -c '^[(][*] @@CONTROL@@ [*][)]$' "$source_template")" -ne 1 ]; then
    echo "expected exactly one control marker in $source_template" >&2
    exit 1
  fi
  if [ "$(grep -c '^    [(][*] @@DISCOVERY_ORDER@@ [*][)]$' "$source_template")" -ne 1 ]; then
    echo "expected exactly one discovery-order marker in $source_template" >&2
    exit 1
  fi
  if [ "$(grep -c '^    [(][*] @@TRACE@@ [*][)]$' "$source_template")" -ne 1 ]; then
    echo "expected exactly one trace marker in $source_template" >&2
    exit 1
  fi
done

if [ "$(grep -c '^    [(][*] @@RANK_WORKLIST@@ [*][)]$' "$discovery_order")" -ne 1 ]; then
  echo "expected exactly one rank-worklist marker in $discovery_order" >&2
  exit 1
fi

simple_output="$output_directory/slrtc_simple.ml"
restarting_output="$output_directory/slrtc_restarting.ml"
trap 'rm -f "$simple_output.tmp" "$restarting_output.tmp" "$output_directory/slrtc_update.ml.tmp"' EXIT HUP INT TERM

generate_solver "$simple_template" Simple "$simple_output"
generate_solver "$restarting_template" Restarting "$restarting_output"

simple_foreign_state='reset_at_close|last_targets|read_dependencies|prepared_targets|deferred_dead|previous_targets|current_targets|min_scope|max_read_rank|outgoing_cells|touched_side|contributions[[:space:]]*:'
if grep -Eq "FEATURES|Features[.]|$simple_foreign_state" "$simple_output"; then
  echo "Simple adapter contains state or features for another variant" >&2
  exit 1
fi

restarting_foreign_state='episode_mode|prepared_targets|deferred_dead|touched_side|max_read_rank|normal_phases'
if grep -Eq "Features[.](variant|normal_phase_reset)|$restarting_foreign_state" "$restarting_output"; then
  echo "Restarting adapter contains state or features for another variant" >&2
  exit 1
fi

for supported_output in "$simple_output" "$restarting_output"
do
  if grep -q '@@[A-Z_]*@@' "$supported_output"; then
    echo "unexpanded marker in $supported_output" >&2
    exit 1
  fi
  if ! grep -q 'mark_controlled target_info target_rank owner_rank;' \
      "$supported_output"; then
    echo "correct read promotion is missing: $supported_output" >&2
    exit 1
  fi
  if ! grep -q 'mark_controlled frame.owner_info source_rank target_rank;' \
      "$supported_output"; then
    echo "correct side promotion is missing: $supported_output" >&2
    exit 1
  fi
  if grep -Eq \
      'mark_controlled target_info owner_rank target_rank|mark_controlled frame[.]owner_info target_rank (source_rank|dependency_rank|read_rank)' \
      "$supported_output"; then
    echo "flipped promotion remains in adapter: $supported_output" >&2
    exit 1
  fi
done

{
  echo '(* GENERATED FILE. DO NOT EDIT.'
  echo '   Source: ocaml/adapters/goblint/goblint_slrtc_update.ml'
  echo '   Regenerate with: make goblint-solvers *)'
  cat "$update_source"
} > "$output_directory/slrtc_update.ml.tmp"
mv "$output_directory/slrtc_update.ml.tmp" \
  "$output_directory/slrtc_update.ml"

trap - EXIT HUP INT TERM
