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

## GitHub verification times

Open [PICO verification](https://github.com/aosen-xiong/pico-proof-compare/actions/workflows/pico.yml) and select a run to see all seven jobs and their comparison table. Download the `pico-comparison` artifact for the CSV and Markdown reports. The CSV includes individual wall times, CPU model, available cores, tool versions, commands and commit.

Pushes to main and pull requests check each system once. For a repeated comparison, select **Run workflow** and choose three or five checks. Each sample starts with a fresh copy of the project. Installed tools, standard libraries and OS file caches may stay warm. The timer includes the native build driver, elaboration, verification and writing outputs. It excludes installation, source copying, Rocq's separate assumption checks and the F* adaptation audit. AnTT runs the native checker with the documented debug profile. Isabelle rebuilds the Pico session over HOL.

Compare complete project build times on the same revision. Runner hardware and parallelism can vary. The Rocq project contains 597 named results and all six ports share 254 mapped statements, with different auxiliary proofs. These timings cannot isolate verifier performance on identical proof terms. Failed or missing jobs have no reported median.
