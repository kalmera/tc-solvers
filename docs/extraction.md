# OCaml libraries and extraction

The generic [`tc-solvers` library](library.md), exposed as `Tc_solvers`, provides
mutable callback solver functors. The extracted reference libraries below expose
the full fuel-bounded machines for testing.

`rocq/extraction/` contains extraction directives. `make regenerate` compiles
these with the validated toolchain, writes `ocaml/extracted/`, and regenerates
the generic library and Goblint adapters. CI requires the result to match the committed generated files.
The OCaml package builds those files without invoking Rocq.

| Dune library | OCaml entry module |
| --- | --- |
| `tc-solvers.extracted.slr.simple` | `Tc_solvers_extracted_simple.Simple` |
| `tc-solvers.extracted.slr.restarting` | `Tc_solvers_extracted_restarting.Restarting` |
| `tc-solvers.extracted.slr.narrowing_fixed_point` | `Tc_solvers_extracted_narrowing_fixed_point.NarrowingFixedPointRuntime` |

The extracted Simple and Restarting libraries provide `FirstDiscovery` functors;
Narrowing Fixed Point provides `Solver`. They take variable, domain, update,
set, and map modules; Restarting and Narrowing Fixed Point also take feature
flags. Proof-law modules and update-credit witnesses are absent from these
runtime interfaces. Each exposes fuel-bounded execution returning `None` when
fuel is insufficient. The examples include discovered side-effect targets.

Extraction erases proofs, not client obligations. Domain order/join, collection
operations, update policies, finite support, and transfer behavior must satisfy
the corresponding Rocq contracts. The proof interfaces require the operation
laws and update-credit witnesses that establish termination.
The integer representation of naturals requires values to remain in range.
Host stack and memory limits remain practical execution constraints.

The specialized Goblint adapters use extracted callback control and handwritten
mutable state operations. Their assumptions additionally cover stable key
identity, lawful hash tables and queues, value immutability, and domain-equivalence
checks. Initial values are retained as constant contributions in every candidate.
They run Goblint postsolving after solving and ignore incremental old data.

Narrowing adapter differential tests compare generated and inlined control with
the full extracted machine, including initial contributions and update policies.
These are implementation checks, not a mechanized adapter-refinement proof.
The proved narrowing-fixpoint instance uses the zero-copy update.
