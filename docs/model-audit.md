# Model and public-interface audit

Audited on 2026-11-29 against `tc-solvers` commit
`2bfa8423221cfecea813d52ed60cf472a555034f` and the clean working copy of
`slr-tc/paper/model.tex` at paper commit
`899b9a82715be6c2d065721f437b1af046f39fca`.
The model's Git blob is `35b99d09b91d5b28c822b11e397f8e0a862c146c`.
The paper repository was inspected read-only.

This is a historical audit of those revisions. Evidence links and definition
names below follow the current source layout; the audited paper locations and
validation record remain pinned to the snapshots above.

The core semantic definitions agree with the intended interpretation of the
paper. All three public solver interfaces prove the required partial
post-solution and cross-domain leastness contracts. No solver or production
proof change is needed for the findings below. The remaining issues concern
explicit assumptions, executable representations, and stale manuscript text
and source links. This audit does not establish correspondence of the mutable
OCaml adapters to the Rocq machines.

## Findings for the paper

### A1. State the constructive height witness explicitly

`model.tex:263` says finite height but does not define the witness required by
the join-update instance. `FINITE_HEIGHT_LAWS` supplies `h : D -> nat`,
invariance under mutual ordering, and strict decrease on strict ascents.
`JoinUpdateLaws` uses this witness to provide natural-valued update credit.
The proofs do not derive a computable height from the ascending chain
condition alone. The old explanation of the witness survives only in the
commented-out `specifications.tex:137`.

Suggested addition near the leastness statement: assume a supplied function
`h : D -> nat` with `a ~= b -> h a = h b` and
`a <= b /\ ~ (b <= a) -> h b < h a`.
This makes the paper's intended constructive assumption visible.
Evidence: [height laws](../rocq/common/Specification.v) and
[join-update instance](../rocq/common/JoinUpdate.v).

### A2. Make the partial-lookup convention explicit

`model.tex:109` and `model.tex:118` apply a partial valuation without saying
explicitly that those lookups must be defined. The intended reading agrees
with Rocq: each read `(y,v)` requires `rho y = Some v`; each side `(y,c)`
requires some `vy` with `rho y = Some vy` and `c <= vy`. In particular, a
bottom side contribution demands its target and imposes that target's own
constraint. A missing entry and `Some bottom` are distinct.

Suggested addition: all partial lookups in these conditions must be defined;
equivalently, side targets belong to `S`, including bottom contributions.
Rocq already packages validity and bounds in the existential observation
witness. It imposes no obligations on excluded owners.
The informal unreachability interpretation at `model.tex:18` does not add a
source-strictness axiom to the transfer trees.
Evidence: [reads_valid, observation_bounds, and post_solution](../rocq/common/Specification.v), and
[bottom-side execution regressions](../rocq/solvers/slr/common/tests/SideMaterialization.v).

### A3. Explain finite root lists and the returned partial store

`model.tex:241` gives `solveFuel` roots of type `2^V` and a partial-function
result. Executables accept finite root lists and return a state or finite
map; the semantic valuation is `fun x => M.lookup values x`.
The post-solution definition depends only on root membership. There is no
claim that root enumeration leaves fuel or arbitrary-policy approximations
unchanged. Infinite comparison domains remain fully supported by leastness.

Suggested clarification: take a finite root set together with an enumeration,
or use a finite root list in the executable signature; interpret the returned
map by its actual partial lookup. This is a representation boundary, not a
restriction of the leastness candidates to finite maps.

The state-returning public total-correctness and total-leastness results imply
the paper's store-returning statements without additional assumptions. The
[checked interface audit](../rocq/common/tests/ModelContracts.v) derives both
statements through only the public functors for every solver.

### A4. Expose the generic discovery-policy contract

`model.tex:185` describes stable injective partial rankings. Simple and
Restarting additionally receive `FINITE_DISCOVERY_ORDER_LAWS`: for every
finite support, a supplied numeric bound covers ranks in every generated
ranking. The stable laws also specify empty lookup and that observing an
already ranked unknown leaves the rank state unchanged.

The two named policies are covered: first discovery uses support cardinality
as a bound; revealed fixed numbering uses one plus the maximum fixed rank in
the support. Narrowing Fixed Point supplies first discovery internally.
Suggested clarification: expose the bound if the theorem quantifies over
arbitrary discovery policies, or state the results for the named lawful
policies. These are implementation-policy laws, not extra constraints on `T`.
Evidence: [stable and finite rank laws](../rocq/solvers/slr/common/DiscoveryOrderLaws.v),
[first discovery](../rocq/solvers/slr/common/DiscoveryOrderLaws.v), and
[fixed numbering](../rocq/solvers/slr/common/DiscoveryOrderLaws.v).

### A5. Active proof prose still describes the legacy leastness theorem

`proofs.tex:214` and `proofs.tex:268` still require source strictness and describe
leastness of the bottom-completed store on a fixed finite support. This is
inconsistent with the new model and describes the obsolete fixed-support interfaces, since removed.
The current public `Leastness` in all three solvers proves leastness
of the actual partial valuation against every partial post-solution, without
source strictness or additional bounds on excluded owners. Successful-run
leastness has no finite-support premise; total leastness adds finite support
to obtain execution.

Suggested change: replace those passages with the current cross-domain
statement and its operational-monotonicity and upper-bound-update premises.
The abstract at `slrtc.tex:46` still uses the older finite-support framing.
`related-work.tex:106` and `conclusion.tex:7` also contain legacy descriptions,
although those files are currently excluded by `slrtc.tex`.
Evidence: [Simple](../rocq/solvers/slr/simple/Theorems.v),
[Restarting](../rocq/solvers/slr/restarting/Theorems.v), and
[Narrowing Fixed Point](../rocq/solvers/slr/narrowing_fixed_point/Theorems.v).

### A6. The source revision and section references need refreshing

`source-links.tex:4` pins `0550d9a6d2a7f3b3bda4e540f8fec1c0df37fde7`.
Inspection of that local Git snapshot confirms its Simple public leastness
theorem still requires source strictness and uses `least_solution_on`.
Those links therefore do not substantiate the new specification. Select and
publish the intended solver snapshot before updating the pin and line anchors;
several anchors now point into different declarations.

Moving the specification into `model.tex` also left active references to
`sec:specifications`, `sec:update-laws`, `sec:observations`,
`sec:correctness-results`, and `sec:monotonicity` without active definitions.
`specifications.tex` is entirely commented out, and `model.tex` defines only
`sec:model`. Restore appropriate labels or retarget those references. This is
a static source finding; no paper build was run or paper files modified.

## Definition correspondence

Paper locations below refer to the audited `model.tex` snapshot.

| Paper concept and lines | Public/common definition | Assessment |
| --- | --- | --- |
| Decidable unknown equality, preorder, bottom, Boolean order and joins, 9–16 | `Interfaces.VAR`, `DOMAIN`, `Specification.DOMAIN_LAWS` | Matches. No antisymmetry is assumed. The explicit commutativity and associativity fields follow from the least-upper-bound laws. |
| Four well-founded tree constructors, 21–44 | `Specification.TREES` and `Syntax` | Matches, including induction over all `Get` branches. |
| Structural observations, 92–105 | `Specification.Make.rhs_observes` | Matches. Repeated reads may disagree. |
| Valid observation and uniqueness, 107–111 | `valid_observation`, `valid_observation_unique` | Matches with A2's defined-lookup convention. Read agreement is equality, not preorder equivalence. |
| Existential post-solution on exactly `S`, 113–119 | `post_solution`, `observation_bounds` | Matches. Bottom owners may emit non-bottom sides. Finite support is absent from the predicate. |
| Leastness across `S` and `S'`, 121–126 | `Specification.Make.solution_le`, `least_solution` | Matches. Candidate valuations are arbitrary functions `V -> option D`. |
| Replay under agreement on recorded reads, 144–148 | `valid_observation` and `reads_valid` | Immediate from the definition: keep the structural observation and transfer its read equalities. `rhs_eval_with` is a separate projection that forgets spawns. |
| Closure under every structural observation, 161–174 | `finite_support`, `rhs_supported_observations`, `finite_support_constructor_witness` | Matches. Includes all read values, side targets, and spawns. `NoDup` on a support witness is a finite-set representation detail. |
| Controlled points and Boolean update kind, 193–223 | `get_ready_state`/`complete_get`, side promotion, `U.update` calls | Matches: read target controlled when its rank is at most the owner's; side source controlled when its rank is at most the target's. Side-policy calls use the side target. |
| Four update laws, 228–235 | `Specification.UPDATE_LAWS` | Matches; the credit law is split into four fields. Stutter closure uses the returned phase independently of same-phase extensionality. |
| Fuel stability and total correctness, 241–256 | `fuel_stable`, `successful_run_correct`, `total_correct` | Matches through A3's representation. Raw machine fuel stability requires no operation laws. Successful-run correctness additionally holds without finite support. |
| Valued-event and common-target monotonicity, 265–287 | `valued_events_le`, `common_read_values_le`, `rhs_effects_monotone`, `rhs_dependencies_monotone` | Exact match, including every matching pair of repeated reads. The dependency condition was not weakened to the tautological target inclusion implied by valued-event ordering. |
| OneBox transition function, 296–315 | `BoxUpdate.OneBoxUpdate` | Matches. Satisfying the standing `UPDATE_LAWS` is a separate obligation from supplying the transition function. |

## Full theorem hypotheses

All generic correctness functors take lawful domains, updates, sets, and maps.
Map laws include lookup/update behavior and the multiset behavior of `values`,
which justifies aggregation. These are contracts on representations of the
paper's mathematical operations. Simple and Restarting also take the stable
and finite discovery-order laws described in A4.

| Result | Additional hypotheses beyond those standing laws |
| --- | --- |
| Semantic termination, sufficient fuel, total correctness | Observation-based finite support. No transfer monotonicity. |
| Correctness of every successful run/store result | Successful execution only; no finite support. |
| Successful-run comparison and leastness | Operational monotonicity at every owner, upper-bound-preserving updates, successful execution. No candidate support/domain finiteness, source strictness, or additional side-effect conditions on excluded owners. |
| Total leastness | Operational monotonicity and finite support, with upper-bound-preserving updates supplied as a module law. |
| Canonical join instance | Preorder joins give upper-bound preservation; A1's supplied height gives the standing update laws. |
| Narrowing Fixed Point successful-run fixedness | OneBox; widening and narrowing bounds; covered-input widening stability; standing update laws; operational monotonicity; enabled controlled-owner recomputation; successful execution. Side effects are permitted; finite support is needed only for total correctness. |
| Restarting fixedness / fallback avoidance | OneBox; widening/narrowing bounds and standing update laws; first discovery; operational monotonicity; no side effects. Fixedness additionally requires controlled-owner recomputation. The current canonical statements omit the unnecessary finite-system premise formerly retained by compatibility statements. |

The four paper Restarting configurations retain disabled controlled-owner
recomputation. Narrowing Fixed Point retains it enabled. Generic correctness
and leastness cover every supported feature combination. The precision laws
are separate from the generic total-correctness laws.

## Validation and boundaries

`rocq/common/tests/ModelContracts.v` originally checked nine generic public-interface
corollaries: store-returning total correctness, total leastness, and
successful-run leastness for each solver. The proofs use public functors only,
expose the standing laws as module parameters, and introduce no axioms or
admitted obligations. Upper-bound-update laws are scoped only to leastness.
The file is registered in `_RocqProject` and included in `make proof-tests`.
It now also checks store-returning successful correctness and fuel stability,
for fifteen corollaries derived from the core state-returning interface.

Existing semantic and solver regressions additionally check missing versus
defined bottom, inconsistent repeated reads, bottom owners with non-bottom
sides, recursive bottom demands, infinite-domain candidates, and systems
where the old source-strictness premise is false.

Audit validation passed: `make proofs proof-tests`, independent
`rocq check -norec TcSolvers.common.tests.ModelContracts`, generated-source
comparison, and `git diff --check`. The paper repository remains clean and
the model blob is unchanged. Production proof sources, algorithms, extracted
outputs, and the paper repository are unchanged by this audit. The mutable
adapter correspondence remains an existing separate obligation, also acknowledged in
`paper/adapter-assumptions.tex:5–15`.
