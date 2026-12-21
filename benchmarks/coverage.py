"""Report reviewed coverage and reject stale source measurements. No prover required."""
import csv
import re
from hashlib import sha256
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def read(path):
    with (root / path).open() as f:
        return list(csv.DictReader(f))


inventory = read("spec/theorem-mapping.csv")
results = read("benchmarks/results.csv")
public = {s for s in (root / "rocq/scripts/public-theorems.txt").read_text().splitlines()
          if s and not s.startswith("#")}
reference = {r["module"] + "." + r["name"] for r in inventory}
assert public <= reference and len(reference) == len(inventory)
covered = {}
for system, pattern in [("Rocq", "rocq/*.v"), ("Lean", "lean/Pico/*.lean"), ("Dafny", "dafny/*.dfy"), ("AnTT", "antt/src/*.antt"), ("Agda", "agda/*.agda"), ("Isabelle", "isabelle/*.thy"), ("F*", "fstar/*.fst")]:
    sources = {p.stem: p for p in root.glob(pattern)}
    rows = [r for r in results if r["system"] == system]
    assert len(rows) == len(sources) and {r["module"] for r in rows} == sources.keys(), system
    for row in rows:
        file = sources[row["module"]]
        assert row["sha256"] == sha256(file.read_bytes()).hexdigest(), f"Remeasure {file}"
    if system == "Rocq":
        print(f"{len(reference)} reference results across {len(sources)} modules")
        continue
    column = "fstar" if system == "F*" else system.lower()
    mappings = [r for r in inventory if r[column]]
    names = {r["module"] + "." + r["name"] for r in mappings}
    assert len(names) == sum(int(r["mapped"]) for r in rows), system
    if system == "AnTT":
        exports = {module + "." + name for module, file in sources.items()
                   for name in re.findall(r"^pub ([\w']+) +:", file.read_text(), re.M)}
        targets = {r["antt"] for r in mappings}
        assert targets <= exports, sorted(targets - exports)
        assert len(targets) == len(mappings), "Repeated AnTT target"
    if system == "Agda":
        signatures = {module + "." + n for module, file in sources.items()
                      for n in re.findall(r"^([\w′-]+) +:", file.read_text(), re.M)}
        targets = {r["agda"] for r in mappings}
        assert targets <= signatures, sorted(targets - signatures)
        assert len(targets) == len(names)
    if system == "Isabelle":
        facts = {module + "." + name for module, file in sources.items()
                 for name in re.findall(r"^lemmas? ([\w\x27]+)", file.read_text(), re.M)}
        targets = {r["isabelle"] for r in mappings}
        assert targets <= facts and len(targets) == len(names), targets - facts
    if system == "F*":
        exports = {module + "." + name for module, file in sources.items()
                   for name in re.findall(r"^let (?:rec )?([\w']+)", file.read_text(), re.M)}
        targets = {r[column] for r in mappings}
        assert targets <= exports and len(targets) == len(names), targets - exports
        print(f"F* covers {len(names)} results including {len(names & public)}/{len(public)} public results")
        continue
    covered[system] = names
    auxiliary = sum(int(r["auxiliary"]) for r in rows)
    print(f"{system} covers {len(names)} results including {len(names & public)}/{len(public)} public results"
          f" and uses {auxiliary} auxiliary declarations")
    print("Public gaps", *sorted(public - names))
common = set.intersection(*covered.values())
print(f"{len(common)} shared reference statements in Lean, Dafny, AnTT, Agda and Isabelle")
for system, names in covered.items():
    for name in sorted(names - common):
        print(system, name)
