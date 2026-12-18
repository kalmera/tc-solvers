# Definitions and public results

Start with [Specification.v](../rocq/common/Specification.v), then read a
solver's definition and `Theorems.v`. These files contain the mathematical
contracts, executable rules, and explicit public theorem statements.

Each solver under `rocq/solvers/slr/` uses the following layout.

```text
<solver>/
  <Solver>.v       executable definitions
  Theorems.v      public results
  proofs/         invariants, intermediate lemmas, and proof constructions
  tests/          concrete clients and regression systems
```

| Solver | Definition | Public functors |
| --- | --- | --- |
| Simple | [Simple.v](../rocq/solvers/slr/simple/Simple.v) | [`Correctness`, `Leastness`](../rocq/solvers/slr/simple/Theorems.v) |
| Restarting | [Restarting.v](../rocq/solvers/slr/restarting/Restarting.v) | [`Correctness`, `Leastness`, `Precision`](../rocq/solvers/slr/restarting/Theorems.v) |

The [specification guide](partial-solutions.md) lists the assumptions and
conclusions of each public result. See the [shared test guide](../rocq/common/tests/README.md)
for instructions on adding a solver.

| Command | Scope |
| --- | --- |
| `make proofs` | Compile the shared definitions, solver proofs and public theorems |
| `make proof-tests` | Also compile the concrete clients, store contracts and Rocq regressions |
| `make check-proofs` | Also run `rocq check` independently on the compiled proof and test modules |
| `make check` | Run the above, compare generated OCaml and run the executable and installation tests |

The regressions exercise side-target demand, repeated effects, spawns,
finite discovery without structural support, stabilization without bounded
credit, and comparison with infinite-domain solutions. `Print Assumptions`
reports dependencies for review. It does not reject assumptions.
