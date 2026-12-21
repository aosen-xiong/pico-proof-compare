"""Measure each theory with its imports from a prebuilt HOL image on macOS."""
import csv
import hashlib
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import time

root = Path(__file__).resolve().parents[1]
os.chdir(root)
exe = shutil.which(os.environ.get("ISABELLE", "isabelle"))
version = subprocess.check_output([exe, "version"], text=True).strip()
sources = sorted(Path("isabelle").glob("*.thy"))
mapping = list(csv.DictReader(open("spec/theorem-mapping.csv")))
results = Path("benchmarks/results.csv")
rows = [r for r in csv.reader(results.open()) if r[0] != "Isabelle"]
subprocess.run([exe, "build", "-c", "-D", "isabelle"], check=True)
subprocess.run(["python3", "benchmarks/compare-isabelle.py"], check=True)
with tempfile.TemporaryDirectory() as tmp:
    for source in sources:
        shutil.copy(source, tmp)
    for source in sources:
        text = source.read_text()
        assert not re.search(r"\b(sorry|oops|axiomatization|skip_proofs|quick_and_dirty)\b", text)
        facts = set(re.findall(r"^(?:lemmas?|inductive_cases) ([\w\x27]+)", text, re.M)) - {"vpa_defs"}
        mapped = {r["isabelle"].split(".")[1] for r in mapping
                  if r["isabelle"].startswith(source.stem + ".")}
        assert mapped <= facts, mapped - facts
        defs = len(re.findall(r"^(?:datatype|type_synonym|fun|definition|abbreviation|inductive) ", text, re.M))
        lines = [line.strip() for line in text.splitlines() if line.strip()]
        proof = 0
        in_fact = in_proof = False
        for line in lines:
            if line.startswith(("lemma ", "lemmas ", "inductive_cases ")):
                in_fact, in_proof = True, False
            elif line.startswith(("definition ", "text ", "abbreviation ", "inductive ", "end")):
                in_fact, in_proof = False, False
            if in_fact and line.startswith(("proof", "using ", "unfolding ", "by ", "lemmas ", "apply ", "inductive_cases ")):
                in_proof = True
            proof += int(in_proof)
        Path(tmp, "ROOT").write_text("session PicoMeasure = HOL +\n  theories " + source.stem + "\n")
        start = time.monotonic()
        pid = os.posix_spawn(exe, [exe, "build", "-c", "-D", tmp], os.environ)
        _, status, usage = os.wait4(pid, 0)
        assert status == 0, source
        rows.append(["Isabelle", version, platform.machine(), source.stem,
                     hashlib.sha256(source.read_bytes()).hexdigest(), len(lines)-proof,
                     proof, defs, len(mapped), len(facts-mapped), round(time.monotonic()-start, 3),
                     usage.ru_maxrss, "HOL / session including imports"])
with results.open("w") as f:
    csv.writer(f, lineterminator="\n").writerows(rows)
