# Partial-solution specification and migration status

The [model/public-interface audit](model-audit.md) compares the merged
definitions and theorem hypotheses with the current paper and records the
remaining manuscript clarifications and source-reference updates.

The target is the working copy of `slr-tc/paper/model.tex`, interpreted using
the decisions in the migration brief. The paper repository is read-only.
The checked baseline is commit `e287cba` on `narrowing-fix`. Execution changes
are developed separately on `codex/side-target-demand`.

All three solvers now demand every side target, including bottom contributions. Their public
successful-run and total-correctness results use the shared partial post-solution
contract; public termination and fuel existence use observation-based finite
support. The precision interfaces also use the shared partial correctness contract.
All three also have checked strong cross-domain leastness. The old fixed-support,
source-strictness results remain explicitly legacy.

## Reading the shared definitions

`rocq/common/ConstraintSemantics.v` provides `Make V D CS`, where `CS` exports
the well-founded inductive trees `Ret`, `Get`, `Side`, and `Spawn`.
The constructor signature includes the inductive structure; distinctness and
induction are not extra semantic axioms.

| Paper notion | Rocq definition | Meaning |
| --- | --- | --- |
| Partial valuation | `partial_valuation` | `V.t -> option D.t`; arbitrary, possibly infinite domain |
| Defined unknown | `defined rho x` | `exists v, rho x = Some v` |
| Structural observation | `rhs_observes t o` | A path recording direct result, reads, side events, and spawns |
| Valid observation | `valid_observation rho t o` | Structural observation with `rho y = Some v` for every read `(y,v)` |
| Post-solution | `post_solution T I rho` | Defined roots; one valid, bounded, closed observation for each defined owner |
| Solution ordering | `solution_le rho rho'` | Every defined value of `rho` has a defined upper value in `rho'` |
| Least solution | `least_solution T I rho` | Post-solution below every partial post-solution for the same system and roots |
| Finite support | `finite_support T I` | A finite list containing roots, closed under all structural observations |

`observation_bounds rho vx o` requires the direct result below `vx`, every side
event `(y,c)` to have a defined target value bounding `c`, and every spawn to
have a defined target. This includes bottom side contributions. Validity and
bounds are packaged together inside the existential owner witness.
The contract says nothing about an owner outside `rho`'s domain.

The observation fields and valuation vocabulary are in `Observations.v`.
`default_value` deliberately has a different name: its missing-to-bottom
lookup is internal bookkeeping and does not establish definedness.
The legacy `observes_at` uses a total valuation and remains for the old proofs.

`SolverSpecifications.Partial` maps a state to the **actual** partial lookup
`fun x => M.lookup (sigma final) x`. Its `correct_final_state` and
`least_final_state` apply the shared contracts to that lookup. The three main
correctness facades expose this module as `PartialSpec`. It takes the existing
semantic module as a parameter, sharing the same observation and replay
relations. All three expose it as `Spec`; the old numerical state contracts
are available under `LegacySpec`. `successful_values_correct` states post-solution correctness
directly for the partial valuation returned by the executable store wrapper.
Default public `Sem` views no longer copy the older numerical
`correct_final_state` or bottom-defaulting `state_valuation` helpers. State
contracts are read through `Spec` or its included definitions; `Sem` supplies
the shared observation vocabulary. Narrowing Fixed Point's execution aliases
use its batched machine.

## Public theorem hypotheses

The correctness functors take `DOMAIN_LAWS`, `UPDATE_LAWS`, collection laws,
and, for Simple and Restarting, stable finite discovery-order laws. Narrowing
Fixed Point supplies its first-discovery order internally. `UPDATE_LAWS`
includes soundness, same-phase extensionality, returned-phase stutter closure,
and equivalence-invariant natural-valued update credit. These laws are module
parameters, in addition to the explicit premises below.

| Public result | Additional premises | Conclusion |
| --- | --- | --- |
| `semantic_termination` | `finite_support T I` | A terminal execution exists |
| `sufficient_fuel` | `finite_support T I` | Some fuel returns a final state |
| `successful_run_correct` | Successful execution | Its actual stored partial valuation is a post-solution |
| `successful_values_correct` | Successful store-returning execution | The returned partial valuation is a post-solution |
| `total_correct` | `finite_support T I` | Successful execution and partial post-solution |
| `successful_run_below` | Operational monotonicity, candidate post-solution, successful execution | Domain inclusion and ordered values below the candidate |
| `successful_run_least` / `successful_values_least` | Operational monotonicity, successful execution | Least partial post-solution |
| `total_least_solution` | Operational monotonicity, `finite_support T I` | Successful execution and least partial post-solution |

The three leastness functors additionally take
`UPPER_BOUND_UPDATE_LAWS`: if old value and input are below a bound, the updated
value is below it. `JoinUpdateUpperBoundLaws` discharges this for joins using
the domain laws. `JoinUpdateLaws` supplies the standing update laws using the
explicit `FINITE_HEIGHT_LAWS` witness. The candidate in `successful_run_below`
is quantified over all functions `V -> option D`.

Fuel stability is also available directly on the machines, without module-law
premises: success at `n` gives the identical state or store at `n + m`.

## Checked semantic lemmas

* `valid_observation_unique` proves exact uniqueness whenever valid observations
  exist. It does not assert existence for an arbitrary partial valuation.
* `valid_observation_replay` and `replay_valid_observation` bridge to partial-store
  replay. Replay forgets spawns, so its reverse bridge supplies an existential
  observation rather than inventing a spawn list.
* `replay_unique`, `observes_at_unique`, and the total-lookup bridge let the old
  proofs share the semantic results. Restarting and Narrowing Fixed Point now
  use those shared proofs, as does Simple's replay determinism proof.
* `post_solution_observation` derives bounds for any other valid observation
  from the existential witness using uniqueness.
* `rhs_supported_observations` proves equivalence of constructor support and
  closure of all structural observations. `finite_system_observation_support`
  and `finite_support_constructor_witness` bridge the finite-support definitions.
  Both directions include reads, side events, and spawns at every read value.

`PartialBounds.Make` takes the existing semantic module and the ordinary domain
laws. Its `post_solution_code` proves the semantic basis for comparison with an
arbitrary candidate partial post-solution: bounded reads lead to bounded direct
results and side contributions, and every referenced read, side, or spawn target
is defined in the candidate. It uses the stronger dependency-monotonicity premise
over every pair of read events at common targets, followed by value monotonicity.
It assumes neither a finite candidate domain, finite support, source strictness,
nor constraints on excluded owners. Each machine's new comparison invariant
connects this result to all reachable configurations.

The existing constructive finite-height update laws are retained. Join updates
use the supplied equivalence-invariant natural-valued height measure. Stutter
closure continues to use the phase returned by the preceding update.

All three executable machines now prove `solve_fuel_stable` and
`solve_values_fuel_stable`: success with fuel `n` returns exactly the same state
or store with fuel `n + m`, without a finite-support premise or operation laws.
The main correctness facades expose these as `fuel_stable` and
`values_fuel_stable`. Narrowing Fixed Point also exposes `solve_values_fuel`,
matching the existing Simple and Restarting store-returning entry points.

## Checked side-target execution repairs

Use join updates on the shared finite chain, roots `[0]`, and

```text
T(0) = Side 1 bottom (Ret bottom)
T(x) = Ret One, for x != 0
```

The system has finite support `[0; 1]` and is operationally monotone. All
standing domain, update, collection, and first-discovery laws have concrete
checked instances. At the baseline, each solver succeeded, stored
`0 -> bottom`, and left `1` missing. All three repaired solvers now store
`1 -> One` as well. Demand is tracked independently of whether the contribution changes the aggregate.
The valuation `0 -> bottom, 1 -> One` is a checked partial post-solution of
this same system.

`rocq/solvers/slr/common/tests/SideMaterialization.v` checks successful partial
post-solutions for all three join-update instances. It also checks the four
paper Restarting settings with controlled-owner recomputation disabled.

Merely inserting `1 -> bottom` would also be insufficient: `T(1)` returns
`One`. The necessary execution change is to demand and solve side targets
even when the contribution is bottom or leaves the aggregate unchanged.
Simple and Restarting track each side-cell target as materialized, queued,
or pending evaluation. Restarting's observation certificates separately retain
actual cell membership, including cells whose numerical value is bottom.
At a terminal state every side-cell target is solved.
The shared `SolverSpecifications.Partial.of_legacy` bridge combines this
closure with existing replay correctness to establish the paper contract,
without a finite-support premise for successful runs.

Narrowing Fixed Point retains batched publication. Publication materializes
a missing target at bottom and queues its own constraint for evaluation.
Materialization consumes discovery credit in the termination measure.
At terminal states every recorded side target is solved, and the stored value
satisfies its own constraint. The narrowing history additionally retains
side-target liveness; dependency and value monotonicity preserve this through
a narrowing wave. Historical publication targets remain live during cleanup.
No new public precision premise is needed.

All three `LeastSolutionMake` functors now expose `successful_run_below`,
`successful_run_least`, `successful_values_least`, and `total_least_solution`.
The comparison candidate is an arbitrary function `V -> option D`, including
larger and infinite domains. Successful-run comparison and leastness require
operational monotonicity and upper-bound-preserving updates, alongside the
standing domain, update, rank, and collection laws. They do not require finite
support or source-strictness. Total leastness adds observation-based finite
support to obtain a successful execution. Join updates satisfy the generic
upper-bound update law and retain the supplied constructive height measure.

`simple/proofs/PartialLeastness.v` maintains numerical bounds, membership of
stored and queued owners and reader wakeups in the candidate domain, and safe
residual code. Read continuations need only be safe at values bounded by the
candidate's defined read value. Bottom-defaulting values occur only in the
internal numerical bounds; no constraint of an excluded owner is evaluated or
assumed satisfied. The legacy numerical primitive lemmas are reused, without
using the old fixed-support or source-strictness comparison theorems.

The old public theorems for all three solvers are retained as
`LegacyLeastSolutionMake`.
The strong public functor is exported directly from its proof module, as in
the Narrowing Fixed Point precision interface, to avoid a Rocq module-wrapper
substitution anomaly. Narrowing Fixed Point places its core comparison helpers
in the existing `Foundation.Make.PartialOrder` module so its batched execution
and comparison proofs share the exact machine instance. Its new
`PartialLeastness.v` handles batched publication, side removal, suspended
commits, and fresh retries; each preserves both domain inclusion and value
bounds. These results cover all feature settings.
The four Restarting registrations still disable controlled-owner recomputation;
Narrowing Fixed Point still enables it.

## Regression and validation entry points

Each solver has a `tests/SideDemand.v` checking recursive bottom side
demands, actual non-bottom values returned by the demanded constraints, and a
self-target which is already materialized. They also check a demanded owner
that remains bottom while emitting a non-bottom side contribution. The OCaml
API regression uses distinct representations of equivalent bottom values.

`rocq/common/tests/PartialSemantics.v` checks missing versus defined-bottom
reads, inconsistent repeated structural reads, a bottom-valued owner emitting
a non-bottom contribution, excluded non-bottom owners, and a least solution
compared with an infinite-domain candidate.

```sh
opam exec -- make proofs proof-tests
opam exec -- make regenerate test
```

The new semantic regressions are part of `proof-tests`. `Print Assumptions`
reports accompany the semantic core and concrete solver regressions. Independent
validation for this checkpoint passed:

* `make proofs` and `make proof-tests`, including all existing public results;
* `make regenerate test`, including OCaml smoke, API, and differential checks
  and the Python installation tests;
* repeated regeneration, with all 56 generated OCaml source/interface files unchanged;
* recursive `rocq check` of the updated shared state specifications and the
  Simple, Restarting, and Narrowing Fixed Point public theorem libraries;
* separate `rocq check -norec` checks of the current public interfaces, precision
  library, and side-demand and closure regression libraries.

The concrete semantic and solver-regression assumption reports are closed under
the global context. No admitted obligations or new axioms were added.

Restarting checkpoint validation: `make proofs proof-tests regenerate test`
passes, including all feature settings, recursive bottom side demands, the
OCaml API regression, and the existing precision regressions. Independent
recursive `rocq check` accepts the public Restarting theorem library.

Narrowing Fixed Point checkpoint validation: all proof libraries and proof
regressions compile, including the repaired precision results. Extraction,
generated adapters, examples, the three OCaml API bottom-demand regressions,
462 library differential cases, Narrowing Fixed Point differential tests, and
four Python installation tests pass.

Independent recursive `rocq check` accepts the Narrowing Fixed Point theorem
library, including its termination and precision dependencies. Concrete
assumption reports for partial correctness, fixedness, combined total
correctness/fixedness, and returned-value correctness are closed under the
global context.

Simple strong-leastness regression: `simple/tests/PartialLeastness.v` combines
reads, a bottom side demand, and a spawn. Its solver result excludes owners
with non-bottom direct results and side effects. A checked candidate defines
every natural number, and the proof explicitly refutes the legacy
source-strictness premise while establishing strong leastness.

Restarting strong leastness uses the existing predicate-parameterized reference
invariants with the candidate domain as their predicate. Frames, queued
owners, stored maps, and residual code remain inside that domain. The new
comparison works for all feature settings. Its matching regression also uses
an infinite-domain candidate and refutes source-strictness. Public proof
builds, regressions, and independent theorem-library checking pass.

Narrowing Fixed Point has the same strong-leastness regression, including an
infinite candidate domain and excluded owners that violate source strictness.
Its existing batched join-update client now uses the shared partial contract
and the stronger public theorem.
