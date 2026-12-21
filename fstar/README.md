# PICO in F*

Use `make fstar` to verify the modules and 212 finite adaptation cases.
Use `make fstar-audit` to refresh the module measurements. Set `FSTAR`
to the verifier executable if needed. The run uses F* 2026.12.20 for Darwin
arm64 with bundled Z3 4.13.3. The release archive SHA-256 is
`67a0145e6028be25656bd9ea31f2a0a373212a41c855a1e1c862739aff9a34e4`.

The driver starts with a fresh directory, verifies modules in dependency
order and reuses only previously checked dependencies and the installed
standard library. Options are `--z3version 4.13.3 --cache_checked_modules`.
Solver limits use the release defaults. The checker, standard prelude,
FStar.List.Tot and Z3 are trusted. No project axioms are added.

A mapped proof includes its signature and body. Counts exclude empty lines.
Memory is the verifier process peak RSS reported by wait4, without summing
concurrent solver memory. Timings exclude installation and the finite suite.
