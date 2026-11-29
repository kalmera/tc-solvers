# Partial solutions and public solver contracts

Simple, Restarting, and Narrowing Fixed Point share one partial post-solution
contract. Every demanded unknown satisfies its own constraint, including
unknowns demanded by bottom side contributions. Leastness orders both domains
and values and compares arbitrary partial post-solutions, including infinite
comparison domains.

The [theorem map](proofs.md) describes the solver interfaces and precision
results. The [model audit](model-audit.md) compares these contracts with a
pinned paper snapshot and records the remaining manuscript clarifications.

## Shared definitions

`rocq/common/ConstraintSemantics.v` provides `Make V D CS`, where `CS` exports
the well-founded inductive trees `Ret`, `Get`, `Side`, and `Spawn`. The
constructor signature includes their induction principle.

| Paper notion | Rocq definition | Meaning |
| --- | --- | --- |
| Partial valuation | `partial_valuation` | `V.t -> option D.t`; arbitrary, possibly infinite domain |
| Defined unknown | `defined rho x` | `exists v, rho x = Some v` |
| Structural observation | `rhs_observes t o` | A path recording direct result, reads, side events, and spawns |
| Valid observation | `valid_observation rho t o` | Structural observation with `rho y = Some v` for every read `(y,v)` |
| Post-solution | `post_solution T I rho` | Defined roots; one valid, bounded, closed observation for each defined owner |
| Solution ordering | `solution_le rho rho'` | Every defined value of `rho` has a defined upper value in `rho'` |
| Least solution | `least_solution T I rho` | Post-solution below every partial post-solution for the same system and roots |
| Finite support | `finite_support T I` | A finite set containing roots, closed under all structural observations |

`observation_bounds rho vx o` requires the direct result below `vx`, every
side event `(y,c)` to have a defined value bounding `c`, and every spawn to
have a defined target. Validity and bounds belong to the same existential
observation witness. The predicate imposes obligations exactly on the domain
of `rho`. A defined owner may have value bottom and emit a non-bottom side
contribution.

Reads use exact equality because the returned value selects a continuation.
Structural observations can record inconsistent repeated reads; validity
excludes such observations. `None` and `Some bottom` remain distinct.
`Observations.default_value` provides an internal bottom-defaulting lookup;
it does not establish semantic definedness.

Executables accept finite root lists and return finite stores. The predicates
use root membership, and `SolverSpecifications.Partial.state_valuation`
interprets a state by its actual lookup `fun x => M.lookup (sigma final) x`.
`correct_final_state` and `least_final_state` apply the shared predicates to
this valuation. Comparison candidates are arbitrary functions, independently
of the executable store representation.

The main correctness facades expose this state contract as `Spec` and
`PartialSpec` and include its definitions. `Sem` supplies the shared
observation vocabulary and execution relations. Narrowing Fixed Point's
public execution relations describe its batched machine.

## Operation laws and theorem hypotheses

The correctness functors take `DOMAIN_LAWS`, `UPDATE_LAWS`, and collection
laws. Simple and Restarting also take stable and finite discovery-order laws,
including a bound on ranks generated from a finite support. First-discovery
and revealed fixed-numbering policies provide these laws. Narrowing Fixed
Point supplies first discovery internally.

`UPDATE_LAWS` requires soundness, same-phase extensionality, returned-phase
stutter closure, and equivalence-invariant natural-valued update credit.
Stutter closure is an independent requirement and uses the phase returned by
the preceding update. These laws are module parameters in addition to the
explicit premises below.

| Public result | Additional premises | Conclusion |
| --- | --- | --- |
| `semantic_termination` | `finite_support T I` | A terminal execution exists |
| `sufficient_fuel` | `finite_support T I` | Some fuel returns a final state |
| `successful_run_correct` | Successful execution | The actual stored partial valuation is a post-solution |
| `successful_values_correct` | Successful store-returning execution | The returned partial valuation is a post-solution |
| `total_correct` | `finite_support T I` | Successful execution and partial post-solution |
| `successful_run_below` | Operational monotonicity, candidate post-solution, successful execution | Domain inclusion and ordered values below the candidate |
| `successful_run_least` / `successful_values_least` | Operational monotonicity, successful execution | Least partial post-solution |
| `total_least_solution` | Operational monotonicity, `finite_support T I` | Successful execution and least partial post-solution |

Operational monotonicity compares structural observations of the same owner.
Dependency monotonicity orders every matching pair of read events at common
targets and then requires inclusion of read targets. Value monotonicity uses
`valued_events_le` on reads to obtain ordered direct results, ordered side
events, and inclusion of spawns. Repeated events retain their full meaning.

All three `LeastSolutionMake` functors additionally take
`UPPER_BOUND_UPDATE_LAWS`: if the old value and input are below a bound, the
updated value is below it. `JoinUpdateUpperBoundLaws` proves this for joins
using the domain laws. `JoinUpdateLaws` supplies the standing update laws from
`FINITE_HEIGHT_LAWS`: a supplied `h : D -> nat`, invariant under mutual
ordering, which strictly decreases on strict ascents.

Successful-run correctness and leastness have no finite-support premise.
Leastness requires no source strictness or additional side-effect bounds on
excluded owners. Finite support is used to obtain a terminating execution.
The separate narrowing-fixedness and fallback-avoidance hypotheses are listed
in the [theorem map](proofs.md).

Raw machines prove `solve_fuel_stable` and `solve_values_fuel_stable` without
operation-law premises: success at `n` returns the identical state or store at
`n + m`. The main correctness facades expose these as `fuel_stable` and
`values_fuel_stable`. Each solver provides `solve_values_fuel`; the checked
[public-interface corollaries](../rocq/common/tests/ModelContracts.v) derive
store-returning total correctness and total leastness from the public results.

## Shared semantic lemmas and comparison proofs

- `valid_observation_unique` proves exact uniqueness whenever valid
  observations exist.
- `valid_observation_replay` and `replay_valid_observation` bridge to partial
  replay. Replay forgets spawns, so the reverse bridge supplies an existential
  observation.
- `post_solution_observation` derives bounds for any valid observation from
  the existential witness using uniqueness.
- `rhs_supported_observations` equates constructor support with closure under
  all structural observations. `finite_system_observation_support` and
  `finite_support_constructor_witness` bridge the finite-support definitions,
  including reads, sides, and spawns at every possible read value.

`PartialBounds.post_solution_code` proves the common comparison argument:
bounded reads produce bounded direct results and side contributions, and all
referenced read, side, and spawn targets are defined in the candidate. It uses
the common-target dependency condition followed by value monotonicity.

Each machine maintains this property for residual code together with value
bounds and membership in the candidate domain. Simple tracks stored and queued
owners and reader wakeups. Restarting uses its reference invariants for maps,
frames, and continuations. Narrowing Fixed Point additionally preserves the
invariant through batched publication, side removal, suspended commits, and
fresh retries. These proofs cover all supported feature settings.

## Side-target demand

For join updates on the finite chain, consider roots `[0]` and

```text
T(0) = Side 1 bottom (Ret bottom)
T(x) = Ret One, for x != 0
```

This operationally monotone system has finite support `[0;1]`. Every solver
returns `0 -> bottom, 1 -> One`: the side target must be evaluated and satisfy
its own constraint. Demand is tracked independently of aggregate change.

Simple and Restarting track each side-cell target as materialized, queued,
or pending evaluation. At termination every side-cell target is solved.
Narrowing Fixed Point publishes side contributions in batches, materializing
missing targets at bottom and queuing their constraints. Its narrowing
history retains side-target liveness through narrowing waves and cleanup.
`SolverSpecifications.Partial.of_legacy` combines this closure with numerical
replay correctness to establish the shared partial contract.

The four paper Restarting registrations disable controlled-owner
recomputation; Narrowing Fixed Point enables it. Their precision guarantees
retain their explicit solver-specific hypotheses.

## Legacy interfaces and proof reuse

`LegacySpec` exposes the numerical state contract, and
`LegacyLeastSolutionMake` retains the fixed-support, source-strictness
results. The total-lookup relation `observes_at` supports internal numerical
proofs; the public partial contract uses `valid_observation`.

The comparison proofs reuse numerical primitive lemmas from the internal
proofs. They establish candidate-domain closure separately and do not use the
legacy fixed-support leastness theorems. Those internal modules remain part
of the proof dependencies. See the [proof organization notes](proofs.md) for
module sharing and public functor exports.

## Regression and validation

| Regression | Coverage |
| --- | --- |
| [PartialSemantics.v](../rocq/common/tests/PartialSemantics.v) | Missing versus defined bottom, inconsistent repeated reads, excluded owners, and infinite-domain candidates |
| [ModelContracts.v](../rocq/common/tests/ModelContracts.v) | Store-returning total correctness, total leastness, and successful-run leastness using only public interfaces |
| [SideMaterialization.v](../rocq/solvers/slr/common/tests/SideMaterialization.v) | Bottom side-target evaluation for all three solvers and the four paper Restarting settings |
| Each solver's `tests/SideDemand.v` | Recursive bottom demands, already materialized targets, and bottom owners with non-bottom side contributions |
| Each solver's `tests/PartialLeastness.v` | Reads, bottom sides, spawns, infinite-domain comparison, and examples where legacy source strictness is false |

Solver regressions are under `rocq/solvers/slr/<solver>/tests/`. OCaml API tests
also cover equivalent representations of bottom; differential and
installation tests cover the extracted references, adapters, and library.

Run the configured validation with:

```sh
opam exec -- make proofs proof-tests regenerate test
python3 tools/check_generated.py
```

`Print Assumptions` reports accompany the semantic and concrete solver
regressions. Independent `rocq check` validates compiled proof libraries and
is useful after proof or module changes; for example:

```sh
opam exec -- rocq check -silent -Q rocq TcSolvers \
  TcSolvers.solvers.slr.simple.Theorems
```

Use the corresponding `restarting.Theorems` and
`narrowing_fixed_point.Theorems` roots to check the other public libraries.
