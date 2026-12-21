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

## Clean builds on GitHub Actions

[Run 50890237404](https://github.com/aosen-xiong/pico-proof-compare/actions/runs/50890237404) checked [b6d04b2](https://github.com/aosen-xiong/pico-proof-compare/commit/b6d04b2a967f6389d41081c383f562c69bc7aab2) three times per system on Ubuntu 24.04 with two logical CPUs per job. All 21 checks passed. Times exclude toolchain installation. [Raw samples and hardware](benchmarks/github-b6d04b2.csv)

| System | Median (s) | Min (s) | Max (s) |
|---|---:|---:|---:|
| AnTT | 6.730 | 6.187 | 7.602 |
| Agda | 7.927 | 7.437 | 8.644 |
| Lean | 11.997 | 11.693 | 12.378 |
| F* | 35.583 | 35.462 | 36.578 |
| Dafny | 53.362 | 53.290 | 53.826 |
| Rocq | 63.575 | 62.915 | 64.350 |
| Isabelle | 83.958 | 83.629 | 84.575 |

Agda checked all 26 project modules in under nine seconds on each run with `--safe --ignore-interfaces`. The [separate proof audit](benchmarks/agda/README.md) double-checks terms and tests the 18 mapped public theorem types. Rocq includes 597 named results. Each port maps 254 of them. CPU models differ across jobs, and AnTT uses its native checker built in debug mode. These are project timings, not a ranking of proof kernels.

## Local verification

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
