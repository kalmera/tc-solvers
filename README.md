# TC Solvers

TC Solvers computes solutions to side-effecting constraint systems on demand.
Starting from a list of roots, a solver evaluates transfer functions that can
read other variables, contribute values to them, or request their evaluation.
A typical use is static analysis, where the dependencies between program
points become known as the analysis runs.

## Choose a solver

Start with **Simple** for a new [OCaml client](docs/library.md). Both solvers
support the same callback interface and update policies.

| Solver | How it revisits variables | When to use it |
| --- | --- | --- |
| [Simple](examples/library/simple.ml) | Keeps ordinary and side update phases throughout a solve | You want a persistent update policy with no additional configuration |
| [Restarting](examples/library/restarting.ml) | Restarts ordinary phases and offers three configuration flags | You need side phase resets, removal of obsolete side contributions, or repeated updates of controlled variables |

With OCaml 5.4 and Dune 3.19 or newer, run the examples from the repository root.

```sh
dune exec ./examples/library/simple.exe
dune exec ./examples/library/restarting.exe
```

Both examples start at variable 0, read variable 2 and send two contributions
to variable 1. Simple stores 2 at variable 1. With the example's Restarting
settings, repeated contributions trigger widening to 5. The examples assert
these results and print the stored bindings in unspecified order.

Use `opam install .` to install the library and add `(libraries tc-solvers)`
to your Dune project. For Goblint, see the [adapter guide](docs/goblint.md).

## What the proofs cover

The Rocq proofs establish constructive total correctness of the two functional
machines under the [specification's assumptions](docs/partial-solutions.md).
The [extracted OCaml references](docs/extraction.md) run those machines with
an explicit fuel limit. The generic library and Goblint adapters use extracted
callback control and handwritten mutable operations. We compare these
implementations against the references in tests. The mutable operations have
no mechanized refinement proof.

See the [public theorems](docs/proofs.md) and the
[guide to reusing the solver tests](rocq/common/tests/README.md).

## Check the repository

In an OCaml 5.4.0 opam switch, install the versions used by CI and run all checks.

```sh
opam install rocq-core.9.1.1 rocq-stdlib.9.1.0 dune.3.23.1 batteries.3.11.0 yojson.3.0.0
opam exec -- make check ROCQ_JOBS=2
```

`make check` compiles the proofs and Rocq regressions, runs `rocq check`,
compares fresh generation with the OCaml sources in the checkout, and runs
the examples, library and installation tests. Use `make test` for the OCaml
and installation checks alone. Edit the generators and run `make regenerate`
to update generated sources.

## License and acknowledgments

Project code is [MIT licensed](LICENSE). The distribution also contains
extracted Rocq Stdlib support code under LGPL-2.1. See the
[third-party notices](docs/third-party.md) and
[acknowledgments](ACKNOWLEDGMENTS.md).
