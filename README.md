# PICO across seven verification systems

This repository compares mechanizations of the same PICO calculus. Start with [qualifier subtyping](spec/qualifiers.md). Track the statement of each result separately from whether the local checker has verified it.

| Directory | System | Status |
|---|---|---|
| rocq | Rocq | Reference snapshot of [pico-rocq](https://github.com/aosen-xiong/pico-rocq/tree/5a085ce10194284053ba4051672b9d0f9117600d) |
| antt | Rattle / AnTT | All five phases verified natively, with 254 mapped statements. Linux dual-kernel rerun pending. See [coverage](antt/NEXT-STAGE.md). |
| lean | Lean 4 | See [progress](PROGRESS.md) |
| agda | Agda | All five phases verified in safe mode with 254 mapped statements |
| isabelle | Isabelle/HOL | All five phases verified with 254 mapped statements |
| dafny | Dafny | See [progress](PROGRESS.md) |
| fstar | F* | All five phases verified with 254 mapped statements |

Run `make fstar` with F* 2026.12.20 and Z3 4.13.3, or `make fstar-audit` to refresh the per-module measurements. Both check 212 adaptation equations.

Run `make isabelle` for the Isabelle theories or `make isabelle-audit` to include finite cases and measurements.

Run `make compare` to compare 212 viewpoint adaptation cases between Rocq and AnTT using Python 3. Run `make antt` for a fresh dual-kernel audit with the matching checker installed per [AnTT instructions](antt/README.md). Checker binaries are excluded from Git. The Rocq snapshot includes its original build instructions and license.

Run `make lean`, `make dafny`, `make antt-native` or `make agda` to verify all five milestones in the respective system. See [progress](PROGRESS.md)
for coverage, [proof engineering notes](benchmarks/engineering-notes.md)
for representation choices, and [results](benchmarks/results.csv) for
per-module measurements.
