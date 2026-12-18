# OCaml libraries and extraction

The generic [`tc-solvers` library](library.md), exposed as `Tc_solvers`, provides
mutable callback solver functors. The extracted reference libraries below expose
the full fuel-bounded machines for testing.

`rocq/extraction/` contains extraction directives. `make regenerate` compiles
these with the validated toolchain, writes `ocaml/extracted/`, and regenerates
the Goblint adapters and generic library. `make check-generated` rebuilds
all three in a temporary directory. It reports missing, changed and obsolete
OCaml files without overwriting the checkout's generated sources. The OCaml
package builds the checked-in files without invoking Rocq.

| Dune library | OCaml entry module |
| --- | --- |
| `tc-solvers.extracted.slr.simple` | `Tc_solvers_extracted_simple.Simple` |
| `tc-solvers.extracted.slr.restarting` | `Tc_solvers_extracted_restarting.Restarting` |

The Simple and Restarting libraries provide `FirstDiscovery` functors.
They take variable, domain, update, set, and map modules. Restarting also
takes feature flags. Solver execution requires no proof arguments in these
runtime interfaces. Each exposes fuel-bounded execution returning `None` when
fuel is insufficient.
