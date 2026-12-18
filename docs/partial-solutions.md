# Partial solutions and public solver contracts

[Specification.v](../rocq/common/Specification.v) defines the common model.
A transfer is a well-founded tree. It can return a value (`Ret`), read another
unknown (`Get`), contribute a value to a target (`Side`), or request a target's
evaluation (`Spawn`).

| Concept | Rocq definition | Meaning |
| --- | --- | --- |
| Partial valuation | `partial_valuation` | A function `V.t -> option D.t` whose domain can be infinite |
| Defined unknown | `defined rho x` | `rho x = Some v` for some value, including bottom |
| Structural observation | `rhs_observes t o` | A path recording the direct result, reads, side events and spawns |
| Valid observation | `valid_observation rho t o` | Every read agrees with a binding in `rho` |
| Post-solution | `post_solution T I rho` | All roots are defined and each defined owner has a valid observation whose direct and side values are bounded by their bindings and whose spawn targets are defined |
| Solution ordering | `solution_le rho rho'` | Each binding of `rho` has an upper bound at the same unknown in `rho'` |
| Least solution | `least_solution T I rho` | A post-solution below every partial post-solution for the same system and roots |

Even a side contribution of bottom requires a binding at its target. A
missing binding cannot satisfy a read of bottom. See the
[partial semantics examples](../rocq/common/tests/PartialSemantics.v).

## Public results

The [Simple](../rocq/solvers/slr/simple/Theorems.v) and
[Restarting](../rocq/solvers/slr/restarting/Theorems.v) functors take laws
for the domain, sets, maps and updates. Their [ranking policies](../rocq/solvers/slr/common/DiscoveryOrderLaws.v)
assign stable, injective ranks bounded on each finite set of observed unknowns.
Both first-discovery and fixed ranks are supported.

| Guarantee | Given a successful run | Given finite discovery | Additional requirements |
| --- | --- | --- | --- |
| Termination | — | `termination` | None |
| Identical final state with extra fuel | `fuel_stable` | — | None |
| Partial post-solution | `successful_run_correct` | `total_correct` | None |
| Least partial post-solution | `successful_run_least` | `total_least_solution` | Operational monotonicity and updates that preserve common upper bounds |
| Narrowing fixedness for Restarting | `successful_run_fixed` | `total_fixed` | Precision assumptions below and `recompute_controlled = true` |

Operational monotonicity constrains both the targets read and the resulting
direct values, side contributions and spawns. Preserving common upper bounds
means that any upper bound of the old value and input also bounds the updated
value. Join satisfies this law. Widening can overshoot such a bound.

Restarting's `Precision` functor uses first-discovery ranks and the
[one-box update](../rocq/common/BoxUpdate.v) with the narrowing laws.
For operationally monotone systems without side effects,
`ordinary_avoids_fallback` shows that ordinary updates never enter the
widening-only fallback. With controlled-owner recomputation enabled,
narrowing a stored value against its direct result leaves it equivalent.

## Finite discovery

`seen` includes the roots and the target of the current `Get`, `Side` or
`Spawn` in any `RunRhs` configuration reachable by `execution`.
`Finite T I` means that one finite list contains all those unknowns.
The public termination theorem proves `Finite T I -> Terminates T I`.

Structural support covers all possible branches, including continuations
for read values that never arise. Both solvers prove
`finite_of_structural_support`. The [generalization example](../rocq/common/tests/Generalization.v)
has finite discovery without structural support.

## Update laws

`UPDATE_LAWS` has two requirements. Domain equivalence means mutual `leq`.

- **Soundness** (`update_sound`) requires the updated value to be at least the new input.
- **Stabilization** (`update_stabilizes`) fixes the update kind and target.
  From any initial phase and value, arbitrary successive inputs can change
  the stored value only finitely often up to equivalence. There is no uniform
  numerical bound.

The constructive premise `stabilizes` says that moving through a finite
sequence of updates to an inequivalent value is a well-founded relation.
An update may keep the old representative when the result is equivalent.
In either case the phase advances as specified by the update.

[Sequences.v](../rocq/common/proofs/Sequences.v) relates this premise to
eventual stability on streams. That equivalence uses excluded middle and
dependent choice. The solver proofs use the constructive premise directly.
[Generalization.v](../rocq/common/tests/Generalization.v) gives a stabilizing
policy for which no natural-valued credit at bottom bounds all runs.
