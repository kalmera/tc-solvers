# Generic solver library

Install `tc-solvers` or run `make ocaml`, then add `(libraries tc-solvers)` to
Dune. The public module is `Tc_solvers`. Its runtime dependencies are OCaml 5.4
and Stdlib. Rocq is needed only for regeneration and proof checking.

## Instantiate a solver

```ocaml
module V = struct
  type t = int
  let equal = Int.equal
  let hash = Hashtbl.hash
end
module D = struct
  type t = int
  let bottom = 0
  let join = max
  let leq = ( <= )
  let widen _ _ = 5
  let narrow old input = max input (old - 1)
end
module U = Tc_solvers.Update.TwoCopy (V) (D)
module Solver = Tc_solvers.Slr.Simple.Make (V) (D) (U)

let system = function
  | 0 -> Some (fun get side spawn ->
      spawn 2;
      side 1 2;
      max 1 (get 2))
  | 2 -> Some (fun _ _ _ -> 1)
  | _ -> None

let solution = Solver.solve system [0]
let side_value = Solver.value solution 1  (* 2 *)
```

This example domain is the finite chain 0 through 5. Keep values within that
range. See `examples/library/` for runnable examples of both solvers.

`Slr.Restarting.Make (V) (D) (U) (Features)` takes three flags,
`side_effect_phase_reset`, `dead_side_elimination`, and `recompute_controlled`.
All eight combinations are supported. Enable `recompute_controlled` to repeat a
changed controlled-owner update even when its RHS does not read itself.
Hash tables and the bitmap worklist are internal. The first-discovery order
and maximum-rank-first work processing match the existing callback adapters.

## Callbacks and results

A system maps a variable to an optional callback. Its arguments let it read a value
(`get`), contribute to another variable (`side`), or request another
variable's solution (`spawn`). The return value is the direct result.
`None` describes a variable without a transfer function. It can still receive
side effects or initial contributions.

Callbacks run synchronously, may be replayed, and must not retain or invoke
these callback arguments after returning. System lookup may repeat.
Its transfer behavior must remain stable during a solve. Do not mutate values
or keys after supplying them. Hashing must agree with equality, and equality
must be stable. Mutable solver state belongs to one invocation. Nested and
successive solves are independent. A single invocation is not a concurrent
callback interface. Callback exceptions propagate to the caller.

`solve ~initial:[variable, value; ...] system roots` creates fresh state. Repeated
initial entries are joined and contribute to every evaluation of their variable.
The value store starts empty. A variable that reads itself during its first
evaluation sees bottom. The solver handles roots from left to right, draining
discovered work before the next root. It then seeds any remaining initial
variables. Repeated side contributions from one source to one target are
joined within an evaluation.

Solutions are abstract. `value solution variable` returns bottom when absent.
`mem` distinguishes absence from a stored bottom. `iter` visits stored bindings
in unspecified hash-table order. A new solve cannot modify an earlier solution.
There is no incremental state, public fuel argument, tracing, or implicit I/O.
Execution is subject to host stack and memory limits. The seed driver uses
an internal fuel limit of `Stdlib.max_int`.

## Updates and proof contracts

An update is an explicit module argument satisfying `Tc_solvers.UPDATE`, with
`variable = V.t`, `value = D.t`, its own `phase`, and the following functions.

```ocaml
val initial_phase : bool -> variable -> phase
val update : bool -> variable -> phase -> value -> value -> phase * value
```

The boolean marks side updates. The final two arguments are the old value and
new input. Ordinary updates receive the owner variable, and side updates receive
the target variable. Phases belong to the algorithm's ordinary/side state and
may reset according to the selected solver configuration.

`Update.TwoCopy (V) (D)` starts with two direct copies, then uses a
widening/narrowing box. If growth resumes during narrowing, it switches to
widening only. `Update.WidenNarrow (V) (D)` starts directly in the box.
Both require `BOX_DOMAIN` and call `widen old input`.
`Update.Join (V) (D)` joins the old value with the input. It is a useful
choice for finite-height domains.

The OCaml module types describe operations. The
[Rocq contracts](partial-solutions.md) also require laws. In particular,
a custom update must return a value above its input and stabilize for each
fixed update kind and target, starting at any phase and value. Equivalence
means mutual `leq`. Total correctness also assumes finite discovery, lawful
domain and collection operations, and a stable, injective ranking with
bounded ranks on finite sets.

The mutable runtime uses extracted callback control. Its state operations
are tested against [extracted reference machines](extraction.md) and have
no mechanized refinement proof.

## Development

Edit public interfaces and wrappers in `ocaml/library/`. The core generator
in `ocaml/library/generate.py` adapts the Goblint templates to the library
interface. Both use the same bitmap worklist. Run `make library` to rebuild
the cores from the current adapters or `make regenerate` to rebuild the
entire chain.
