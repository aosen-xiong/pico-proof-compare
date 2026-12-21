"""Time only clean project builds. Aggregate only complete successful runs."""
import csv
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

COMMANDS = {
    "rocq": ("Rocq", "rocq --version",
             "cd rocq && rocq makefile -f _RocqProject -o CoqMakefile && make -f CoqMakefile -j2"),
    "lean": ("Lean", "cd lean && lean --version", "cd lean && lake build"),
    "antt": ("AnTT", "echo 3237c1496bb7566637d2bacf51c67d8c984d4e56-debug",
             "cd antt && antt check --no-cache src"),
    "agda": ("Agda", "agda --version", "cd agda && agda --safe --ignore-interfaces Pico.agda"),
    "isabelle": ("Isabelle", "isabelle version", "isabelle build -c -D isabelle"),
    "dafny": ("Dafny", 'echo "$(dafny --version) / $(z3 --version)"',
              'dafny verify --solver-path "$(command -v z3)" --verification-time-limit 120 dafny/*.dfy'),
    "fstar": ("F*", "fstar.exe --version", "python3 benchmarks/check-fstar.py --project-only"),
}
OUT = Path("timings")


def run(key):
    label, version, command = COMMANDS[key]
    repeats = int(os.getenv("REPEATS", "1"))
    if repeats not in (1, 3, 5):
        raise ValueError("Expected 1, 3 or 5 checks")
    info = subprocess.check_output(["bash", "-ec", version], text=True).splitlines()[0]
    cpu = platform.machine()
    if Path("/proc/cpuinfo").exists():
        cpu = next((s.split(":", 1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                    if s.startswith("model name")), cpu)
    record = dict(system=label, version=info, cpu=cpu, cores=len(os.sched_getaffinity(0))
                  if hasattr(os, "sched_getaffinity") else os.cpu_count(),
                  sha=os.getenv("GITHUB_SHA", "local"), repeats=repeats,
                  status="failed", seconds=[], command=command)
    OUT.mkdir(exist_ok=True)
    path = OUT / (key + ".json")
    print(label, info, command, flush=True)
    try:
        for trial in range(repeats):
            with tempfile.TemporaryDirectory() as tmp:
                # No project outputs are shared across samples.
                shutil.copytree(key, Path(tmp, key), ignore=shutil.ignore_patterns(
                    ".lake", "*.agdai", "*.vo", "*.vos", "*.vok", "*.glob",
                    "*.checked", "CoqMakefile*", ".coq-native", "_build", "_opam"))
                if key == "fstar":
                    for name in ("spec/theorem-mapping.csv", "benchmarks/results.csv",
                                 "benchmarks/check-fstar.py"):
                        Path(tmp, name).parent.mkdir(exist_ok=True)
                        shutil.copy(name, Path(tmp, name))
                start = time.perf_counter()
                subprocess.run(["bash", "-ec", command], cwd=tmp, check=True)
                elapsed = round(time.perf_counter() - start, 4)
                record["seconds"].append(elapsed)
                print(f"{label} sample {trial+1} took {elapsed}s", flush=True)
                if key == "rocq" and trial == 0:
                    for test in ("check-no-axioms-admits", "check-public-assumptions"):
                        subprocess.run(["python3", f"scripts/{test}.py", "."],
                                       cwd=Path(tmp, key), check=True)
        record["status"] = "passed"
    finally:
        path.write_text(json.dumps(record, indent=2) + "\n")


def compare():
    lines = ["## Clean PICO verification", "",
             "| System | Status | Samples | Median (s) | Min (s) | Max (s) |",
             "|---|---|---:|---:|---:|---:|"]
    with open("comparison.csv", "w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["system", "status", "samples", "median_s", "min_s", "max_s",
                         "seconds_json", "version", "cpu", "cores", "sha", "command"])
        for key, (label, _, _) in COMMANDS.items():
            path = OUT / (key + ".json")
            data = json.loads(path.read_text()) if path.exists() else {}
            values = data.get("seconds", [])
            status = data.get("status", "missing")
            stats = ["—"] * 3
            if status == "passed" and values and len(values) == data["repeats"]:
                stats = [f"{fn(values):.3f}" for fn in (statistics.median, min, max)]
            row = [label, status, str(len(values)), *stats]
            lines.append("| " + " | ".join(row) + " |")
            writer.writerow(row + [json.dumps(values)] + [data.get(x, "") for x in
                             ("version", "cpu", "cores", "sha", "command")])
    lines += ["", "Elapsed wall time excludes toolchain setup and separate audits. "
              "Rocq checks the full 597-result reference. The six ports share 254 mapped results. "
              "AnTT uses its native checker in a debug build. Runner CPUs and proof workloads vary. "
              "See the CSV for hardware, commands and raw samples."]
    report = "\n".join(lines) + "\n"
    Path("comparison.md").write_text(report)
    if "GITHUB_STEP_SUMMARY" in os.environ:
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
            summary.write(report)
    print(report)


if __name__ == "__main__":
    compare() if sys.argv[1] == "compare" else run(sys.argv[1])
