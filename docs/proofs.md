# Definitions and public results

The [partial-solution specification guide](partial-solutions.md) describes
the shared semantics, operation laws, comparison proofs, and side-target
demand. All three solvers use the shared partial
contract for public correctness, with observation-based finite support for
termination and fuel existence. The precision interfaces use the same partial
contract. The main facades expose `Spec`, `PartialSpec`, and the explicit
`LegacySpec` view. They expose fuel stability for states and returned stores,
and `successful_values_correct` directly for returned partial valuations.
All three `LeastSolutionMake` functors prove strong leastness across arbitrary
partial post-solution domains, including infinite comparison domains. Their
old fixed-support results are retained in `LegacyLeastSolutionMake`. Successful
runs are least under operational monotonicity and upper-bound-preserving
updates, without finite support or source strictness. Total leastness adds
observation-based finite support for termination.

The default `Sem` views contain the shared observation semantics and execution
relations. State contracts live in `Spec`: `state_valuation` is the actual
partial lookup and `correct_final_state` is the shared existential
post-solution. The old numerical contracts are exposed through `LegacySpec`
and the explicit legacy leastness functors. Narrowing Fixed Point's public
execution relations refer to its batched machine.

The Rocq namespace is `TcSolvers`. Each SLR solver has its algorithm and public
`Theorems.v` in `rocq/solvers/slr/<solver>/`; internal proofs and constructive
example systems remain beside it. Shared concrete instances live in
`rocq/common/instances/`.

| Solver directory | Algorithm | Public results |
| --- | --- | --- |
| `simple` | `Simple.v` | Total correctness; leastness under upper-bound-preserving updates |
| `restarting` | `Restarting.v` | Total correctness for all eight feature settings; leastness; ordinary-system absence of fallback; narrowing fixedness with controlled-owner recomputation |
| `narrowing_fixed_point` | `NarrowingFixedPoint.v` | Total correctness for all eight feature settings; leastness; monotone-system owner fallback avoidance; narrowing fixedness with controlled-owner recomputation |

Each public correctness interface follows the paper's order: `semantic_termination`,
`sufficient_fuel`, `successful_run_correct`, then `total_correct` as a corollary
combining sufficient fuel with successful-run correctness.
Public theorem interfaces expose the definitions necessary to read their statements.
Simple and Restarting expose `Make` and `LeastSolutionMake`, with explicit rank
policies and laws. Narrowing Fixed Point exposes `Correctness` for arbitrary
updates, `Make` for OneBox narrowing fixedness, and `LeastSolutionMake` for
upper-bound-preserving updates. Restarting additionally exposes `OrdinaryFixedPointMake`.
Both fixedness interfaces expose `WithLaws.WithCollections.successful_run_fixed`,
which adds narrowing fixedness to the successful run supplied by `total_correct`.
They expose `solved`, `replay`, `correct_final_state`, `monotonic_system`, and
`narrowing_fixed`. Fixedness includes replay existence and applies to every
final-state replay of every solved owner, including non-roots.
Restarting separately requires `no_side_effects`; spawns are allowed. Its
compatibility statement `successful_run_fixed` takes a finite-system witness;
`successful_run_fixed_unbounded` exposes the same guarantee without that
premise. Both solvers need finite support for total correctness.
Both use first-discovery ranking and require `recompute_controlled = true` for
fixedness. Disabling it retains reader wakeups and side-source repairs.
Only Narrowing Fixed Point additionally requires `WIDEN_STABILITY` and
includes incoming side contributions in its fixedness equation.

Restarting's `OrdinaryFixedPointMake.WithLaws.WithCollections` also exposes
`ordinary_avoids_fallback`: finite support, `monotonic_system`, and
`no_side_effects` imply `avoids_fallback tf roots`. This means that every
configuration reachable from `R.initial_config roots` has
`control_avoids_fallback`: every active and suspended owner frame has a phase
other than `U.Widen`. It covers the whole run, including unfinished prefixes,
and requires neither successful termination nor `recompute_controlled = true`.
All eight feature settings satisfy this property with first-discovery ranking;
ordinary systems may still spawn unknowns.
`ordinary_avoids_fallback_unbounded` exposes this guarantee without a
finite-system premise. Initial `BoxW` widening and restarts
into `BoxW` are allowed; the theorem excludes the permanent fallback `Widen`.

Narrowing Fixed Point's `Make.WithLaws.WithCollections` exposes
`monotonic_avoids_fallback`: `monotonic_system tf` implies
`avoids_fallback tf roots` for all eight feature settings. This covers active
and suspended owner frames throughout every reachable prefix, including
systems with side effects and spawns. It requires neither finite support nor
controlled-owner recomputation. Side-cell phases are outside this invariant.
Its `successful_run_fixed` additionally requires `recompute_controlled = true`;
the fixedness equation joins each owner's replayed direct result with the
stored incoming side contributions.

`common/ConstraintSemantics.v` defines the shared existential `post_solution`:
roots are defined, and each defined owner has a valid observation with bounded
direct result, defined and bounded side targets, and defined spawns.
`common/SolverSpecifications.v` applies this contract to the actual stored
partial valuation as `correct_final_state`. It also supplies solvedness,
replay, operational monotonicity, absence of side effects, and narrowing
fixedness parameterized by its input. The fixed-support `post_solution_on`
contract is retained for the explicit legacy theorems.
The theorem files include these definitions and state the main results;
Restarting's internal observation conversion stays in its fixedness proof.
Common domain, collection, update, and finite-support laws are also in `rocq/common/`.
Rank discovery and shared SLR control are in `rocq/solvers/slr/common/`.
For example:

```coq
From TcSolvers Require Import solvers.slr.simple.Theorems.
```

Termination uses finite support and update-change credits. Leastness requires
operational monotonicity and upper-bound-preserving updates, instantiated by
join iteration with a constructive finite-height witness. Its comparison
candidate may have a larger or infinite domain. The Narrowing Fixed Point
precision result additionally assumes operational monotonicity,
direct-widening upper bounds, narrowing bounds, and `WIDEN_STABILITY`: if
`input` is below `old`, then `widen old input` is equivalent to `old`.

A controlled owner's update reads its previous value even when its RHS does not
read the owner. With `recompute_controlled = true`, both solvers queue a changed
controlled owner for another evaluation with the returned phase. The option is
enabled in `AllEnabledFeatures`. `ReaderWakeupsOnlyFeatures` disables it.
Fixedness follows from the eventual stable commit. Generic correctness,
termination, and join leastness hold with either setting. Recorded reader
wakeups and side-source repairs remain active.

`make proofs` checks the generic proof units and all three public theorem files.
Each facade retains concrete `Instances` using the shared finite chain, whose
slow narrowing needs several updates to stabilize.
`make proof-tests` checks executable regression systems, reader wakeups,
effectful fanout, and recursive spawn closure. A missing-spawn regression shows
that numerical satisfaction alone does not form a post-solution.
The examples do not re-instantiate the full fixedness proof for each system.
The regression files report assumptions for public correctness, leastness,
fallback avoidance, and total fixedness. These reports include dependencies on
intermediate lemmas. `Print Assumptions` is informational; it does not fail the
build if an assumption appears. Simple's two public assumption reports remain
in its theorem file.

Independent validation with `rocq check` is useful after substantial proof or
module changes and before merging. It checks compiled libraries separately
from ordinary compilation and can be run manually when needed.

Restarting's internal narrowing-stability proof supports the public no-fallback
theorem. The fixed-rank counterexample explains why the public theorem uses
first-discovery ranking.

The shared semantic comparison argument is in `common/PartialBounds.v`.
Each solver's `PartialLeastness.v` connects it to the machine's numerical
bounds, candidate-domain closure, and safe residual code. The public
`LeastSolutionMake` exports the proof functor directly, as does the Narrowing
Fixed Point precision interface. Narrowing Fixed Point shares its core
comparison helpers through `Foundation.Make.PartialOrder` so that the batched
execution and comparison proofs use the same machine instance. Preserve this
sharing when changing module boundaries and check the compiled libraries.
