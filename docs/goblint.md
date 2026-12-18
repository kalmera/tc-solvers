# Goblint adapters

For the generic solver API, see the [`tc-solvers` library](library.md).

The installer registers five solvers.

| Identifier | Algorithm | Side reset | Dead-side elimination |
| --- | --- | --- | --- |
| `slrtc_s` | Simple | — | — |
| `slrtc_r` | Restarting | no | no |
| `slrtc_rs` | Restarting | yes | no |
| `slrtc_rd` | Restarting | no | yes |
| `slrtc_rds` | Restarting | yes | yes |

The four Restarting registrations disable controlled-owner recomputation.
Direct integrations can set Restarting's `recompute_controlled` flag.
Reader wakeups and side-source repairs remain active with either setting.

All five use extracted callback control, the bitmap worklist, and `CopyUpdate`
(two copies followed by the widening/narrowing box).
`SLRTC_TRACE` is disabled by default.

```sh
python3 ocaml/adapters/goblint/install.py /path/to/analyzer
make -C /path/to/analyzer release
```

The installer copies the four owned modules and backs up replaced files beneath
the analyzer's Git directory. Existing registrations outside this set remain in
place. Choose a checkout without conflicting duplicate registrations.

`make goblint-solvers` rebuilds proofs, extraction, and adapters.
`make goblint-adapters` reuses committed extraction. Generators and templates live
in `ocaml/adapters/goblint/`. They write to the `generated/` subdirectory.
