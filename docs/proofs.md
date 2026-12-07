# Definitions and public results

Start with [Specification.v](../rocq/common/Specification.v), then read a
solver's definition and `Theorems.v`. These files contain the mathematical
contracts, executable rules, and explicit public theorem statements.
The [specification guide](partial-solutions.md) explains the definitions and
hypotheses in more detail.

Each directory under `rocq/solvers/slr/` has this layout:

```text
<solver>/
  <Solver>.v       executable definitions
  Theorems.v      public results
  proofs/         invariants, intermediate lemmas, and proof constructions
  tests/          concrete clients and regression systems
```

| Solver | Definition | Public functors |
| --- | --- | --- |
| Simple | [Simple.v](../rocq/solvers/slr/simple/Simple.v) | `Correctness`, `Leastness` |
| Restarting | [Restarting.v](../rocq/solvers/slr/restarting/Restarting.v) | `Correctness`, `Leastness`, `Precision` |
| Narrowing Fixed Point | [NarrowingFixedPoint.v](../rocq/solvers/slr/narrowing_fixed_point/NarrowingFixedPoint.v) | `Correctness`, `Leastness`, `Precision` |

`Specification.v` contains the four transfer-tree constructors, structural and
valid observations, existential partial post-solutions, cross-domain solution
ordering, operational monotonicity, observation-based finite support, execution
and precision properties, and client operation laws. `Interfaces.v` supplies
only primitive operation signatures. `JoinUpdate.v` and `BoxUpdate.v` implement
the join and OneBox updates; concrete domains and collections are under
`common/instances/` and `common/Collections.v`.

## Correctness and leastness

All three public correctness functors expose `Sem` for the shared mathematical
model and the executable machine (`R`, or `N` for Narrowing Fixed Point's
batched transition). Their conclusions apply `Sem.post_solution` and
`Sem.least_solution` directly to the actual stored partial lookup. There is
no separate public state-contract wrapper to unfold.

Each public file has the same two core modules. `Correctness` states
`semantic_termination`, `sufficient_fuel`, `fuel_stable`,
`successful_run_correct`, and `total_correct`. Termination and fuel existence
require observation-based finite support. Successful-run correctness and fuel
stability have no finite-support premise.

`Leastness` states `successful_run_least` and `total_least_solution`.
Comparison candidates are arbitrary partial valuations, including larger and
infinite domains. Leastness requires operational monotonicity and
upper-bound-preserving updates; join updates supply the latter. Total leastness
also requires finite support. The standing join-update laws use a supplied
constructive height witness.

The local notation `valuation final` means exactly
`fun x => M.lookup (R.sigma final) x`. It adds no public definition or predicate.
The executable convenience `solve_values_fuel` still projects the stored map.
Its correctness, leastness, and fuel-stability corollaries live under
`proofs/`, together with the comparison lemma `successful_run_below`.
[ModelContracts.v](../rocq/common/tests/ModelContracts.v) derives the paper's
store-returning guarantees from the seven public core statements.

Simple and Restarting accept explicit rank policies and their stable and
finite discovery laws. Narrowing Fixed Point supplies first discovery.
Generic correctness and leastness cover every supported feature combination.
The four paper Restarting registrations disable controlled-owner recomputation;
Narrowing Fixed Point enables it.

## Precision

Restarting and Narrowing Fixed Point additionally provide
`Precision.WithLaws.WithCollections`, which exposes `successful_run_fixed`.
The guarantee uses `Sem.narrowing_fixed_with`: every solved owner has a valid
observation, and every valid observation leaves its value equivalent under
narrowing. Restarting uses the direct result as input; Narrowing Fixed Point
joins it with stored incoming side contributions. Both require operational
monotonicity, first discovery, OneBox widening/narrowing bounds and standing
update laws, and `recompute_controlled = true`. Restarting additionally
requires `Sem.no_side_effects`; spawns are allowed. Narrowing Fixed Point
permits side effects and additionally requires `WIDEN_STABILITY`: widening
with an input below the old value returns an equivalent value.

The corresponding `total_fixed` and `total_correct_and_fixed` theorems add
finite support to obtain successful execution. Successful-run fixedness has
no finite-support premise.

Restarting's `ordinary_avoids_fallback` requires operational monotonicity and
absence of side effects. Narrowing Fixed Point's `monotonic_avoids_fallback`
requires operational monotonicity and permits sides and spawns. Both use
`Specification.avoids_fallback`: every active and suspended owner phase stays
outside permanent fallback `U.Widen` throughout every reachable prefix.
Neither result requires termination, finite support, or controlled-owner
recomputation. Initial `BoxW` widening and restarts into `BoxW` are allowed.
Narrowing Fixed Point's side-cell phases are outside this invariant.

## Proof organization and checks

Shared uniqueness, replay, and support bridges live in
[common/proofs/Semantics.v](../rocq/common/proofs/Semantics.v).
[State.v](../rocq/common/proofs/State.v) converts numerical replay certificates
and target closure into the partial contract.
[Bounds.v](../rocq/common/proofs/Bounds.v) proves the common comparison argument.
Each solver's `proofs/Leastness.v` establishes candidate-domain closure and
value bounds for its machine. Numerical comparison primitives and phase
invariants remain under `proofs/`. The shared semantic instance supplies a
lightweight `Public` view: transparent aliases preserve observation-type
identity while leaving replay and support helpers in the proof modules. Narrowing Fixed Point's
`Foundation.v` preserves a shared machine instance for its batched proofs.

The public files state results explicitly and delegate their proofs to these
modules. They contain no concrete instances, invariant constructions, or
compatibility theorem families. `tests/Clients.v` instantiates public functors
with the shared finite chain; regressions reuse these clients. Rank discovery
and shared SLR control are in `rocq/solvers/slr/common/`.

```coq
From TcSolvers Require Import solvers.slr.simple.Theorems.
```

`make proofs` checks the generic proofs and public theorem files.
`make proof-tests` checks the concrete clients, fifteen public-interface corollaries,
reader wakeups, side-target evaluation, effectful fanout, recursive spawn
closure, and infinite-domain comparison. Assumption reports belong to the
regressions; `Print Assumptions` is informational and does not itself reject
an assumption. Independent `rocq check` checks compiled libraries separately
from ordinary compilation and is useful after module changes.
