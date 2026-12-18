# Reusing the solver tests

The files here import only common modules. Each solver supplies its own
clients, executable runs and reachability proofs in its `tests/` directory.
Use [Simple](../../solvers/slr/simple/tests/) as a starting point.

1. In `Clients.v`, instantiate the public theorems with the `Chain` instance
   and join updates. Also instantiate [ModelContracts](ModelContracts.v)
   for arbitrary lawful parameters to check the store API. The correctness
   and leastness checks can be used independently.
2. In [Shared.v](../../solvers/slr/simple/tests/Shared.v), apply
   [SideDemand.Make](SideDemand.v) and, for solvers with a leastness result,
   [PartialLeastness.Make](PartialLeastness.v). Supply the transfer trees,
   full semantics with observation constructors, state type and public client
   from the same instantiation. Choose fuel for the concrete examples here.
3. For finite discovery, use [Generalization.ExampleSystem](Generalization.v)
   and prove that the solver preserves the invariant on reachable configurations.
   The [Simple proof](../../solvers/slr/simple/tests/FiniteDiscovery.v) shows
   how to apply the public termination theorem without a fuel bound.
4. List the new files in `_RocqProject`. Run `make proof-tests` to check every
   registered Rocq test, including [PartialSemantics](PartialSemantics.v).

For OCaml, register the solver with `check_solver` in
[api.ml](../../../tests/library_api/api.ml). If the solver also has a Goblint
adapter and an extracted reference, add the three implementations to
`CheckPolicy.solvers` in [differential.ml](../../../tests/library/differential.ml).
Run `make test` to check the examples, library and installation.
