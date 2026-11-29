# Partial-solution specification and migration status

The target is the working copy of `slr-tc/paper/model.tex`, interpreted using
the decisions in the migration brief. The paper repository is read-only.
This checkpoint adds the shared semantics alongside the existing public proofs.
The old public correctness and leastness results have **not** yet been replaced.
In particular, a successful run of the current algorithms need not satisfy the
new post-solution contract; the checked obstruction below explains why.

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
correctness facades expose this module as `PartialSpec`, alongside their
existing `Spec`; the existing `successful_run_correct` still proves `Spec`.

## Checked semantic results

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
nor constraints on excluded owners. Connecting this result to each machine's
reachable configurations remains to be done.

The existing constructive finite-height update laws are retained. Join updates
use the supplied equivalence-invariant natural-valued height measure. Stutter
closure continues to use the phase returned by the preceding update.

All three executable machines now prove `solve_fuel_stable` and
`solve_values_fuel_stable`: success with fuel `n` returns exactly the same state
or store with fuel `n + m`, without a finite-support premise or operation laws.
The main correctness facades expose these as `fuel_stable` and
`values_fuel_stable`. Narrowing Fixed Point also exposes `solve_values_fuel`,
matching the existing Simple and Restarting store-returning entry points.

## Checked obstruction in the current algorithms

Use join updates on the shared finite chain, roots `[0]`, and

```text
T(0) = Side 1 bottom (Ret bottom)
T(x) = Ret One, for x != 0
```

The system has finite support `[0; 1]` and is operationally monotone. All
standing domain, update, collection, and first-discovery laws have concrete
checked instances. Each current solver succeeds, stores `0 -> bottom`, and
leaves `1` missing. A bottom contribution does not change the aggregate, so
it does not trigger solving the target.
The valuation `0 -> bottom, 1 -> One` is a checked partial post-solution of
this same system.

`rocq/solvers/slr/common/tests/SideMaterialization.v` proves this for all three
join-update instances. Its `no_fuel_returns_a_partial_post_solution` results
use fuel stability to rule out *any* successful fuel returning a valid partial
post-solution for this input, not just the chosen concrete fuel. These concrete
counterexample theorems are closed under the global context.
The same file checks successful execution with the missing target in all four
paper Restarting settings with controlled-owner recomputation disabled.

Merely inserting `1 -> bottom` would also be insufficient: `T(1)` returns
`One`. The necessary execution change is to demand and solve side targets
even when the contribution is bottom or leaves the aggregate unchanged.
The replacement successful-run correctness and total-correctness theorems
cannot be proved for the current algorithms.

The next implementation checkpoint must establish this demand behavior and its
invariants, then connect the candidate-domain comparison to reachability,
complete strong leastness, and migrate the public correctness and precision
interfaces. The old source-strictness path remains explicitly legacy; it is
not a hypothesis of the new semantics or candidate comparison lemma.
The four Restarting registrations still disable controlled-owner recomputation;
Narrowing Fixed Point still enables it.

## Regression and validation entry points

`rocq/common/tests/PartialSemantics.v` checks missing versus defined-bottom
reads, inconsistent repeated structural reads, a bottom-valued owner emitting
a non-bottom contribution, excluded non-bottom owners, and a least solution
compared with an infinite-domain candidate.

```sh
opam exec -- make proofs proof-tests
opam exec -- make regenerate test
```

The new semantic regressions are part of `proof-tests`. `Print Assumptions`
reports accompany the semantic core and concrete counterexamples. Independent
validation for this checkpoint passed:

* `make proofs` and `make proof-tests`, including all existing public results;
* `make regenerate test`, including OCaml smoke, API, and differential checks
  and the Python installation tests;
* repeated regeneration, with all 58 generated files unchanged;
* recursive `rocq check` of the shared semantics, comparison module, state
  specifications, and all three public theorem libraries;
* separate `rocq check -norec` checks of both new regression libraries after
  their dependencies had passed the preceding recursive check.

The concrete semantic and counterexample assumption reports are closed under
the global context. No admitted obligations or new axioms were added.
