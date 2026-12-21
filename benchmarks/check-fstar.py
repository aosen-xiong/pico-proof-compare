"""Verify PICO in a new directory, reusing only checked dependencies within this run."""
import csv
import hashlib
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
os.chdir(root)
exe = shutil.which(os.environ.get("FSTAR", "fstar.exe"))
if not exe:
    sys.exit("Set FSTAR to the path of fstar.exe")
version = subprocess.check_output([exe, "--version"], text=True).splitlines()[0]
solver = "4.13.3"
opts = [exe, "--z3version", solver, "--cache_checked_modules"]
sources = [Path("fstar", "Pico." + name + ".fst")
           for name in ("Syntax", "ViewpointAdaptation", "Helpers", "Subtyping", "Lookup", "Typing", "Dispatch", "Refinement", "Runtime", "Bigstep", "Reachability", "Properties", "HeapChange", "CallFrame", "Soundness", "Writes", "Immutable", "Confinement", "ReadonlyFrame", "Labels", "LabelHeap", "LabelCall", "LabelProof", "ReadonlyState", "Examples")]
assert set(sources) == set(Path("fstar").glob("*.fst"))
mapping = [r["fstar"] for r in csv.DictReader(open("spec/theorem-mapping.csv")) if r["fstar"]]
assert len(mapping) == len(set(mapping))
results = Path("benchmarks/results.csv")
rows = [r for r in csv.reader(results.open()) if r[0] != "F*"]
checked = set()

with tempfile.TemporaryDirectory() as tmp:
    for source in sources:
        shutil.copy(source, tmp)
        text = source.read_text()
        assert not re.search(r"\b(admit|assume|lax|admit_smt_queries|unsafe)\b|#(set|push)-options", text)
        assert text.startswith("module " + source.stem + "\n")
        mapped = {n for n in mapping if n.startswith(source.stem + ".")}
        decls = list(re.finditer(r"^(?:noeq type|type|let(?: rec)?) ([\w']+)", text, re.M))
        proof = aux = defs = 0
        for i, match in enumerate(decls):
            block = text[match.start():decls[i+1].start() if i+1 < len(decls) else len(text)]
            name = source.stem + "." + match[1]
            if name in mapped:
                checked.add(name)
            if name in mapped or re.search(r":\s*Lemma\b", block):
                proof += sum(bool(s.strip()) for s in block.splitlines())
                aux += int(name not in mapped)
            else:
                defs += 1
        start = time.monotonic()
        proc = subprocess.Popen(opts + [source.name], cwd=tmp)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
        if proc.returncode:
            sys.exit(proc.returncode)
        elapsed = time.monotonic() - start
        rss = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
        lines = sum(bool(s.strip()) for s in text.splitlines())
        rows.append(["F*", version + " / Z3 " + solver, platform.machine(), source.stem,
                     hashlib.sha256(source.read_bytes()).hexdigest(), lines-proof,
                     proof, defs, len(mapped), aux, round(elapsed, 3), rss,
                     "F* prelude and list library / Z3"])
    assert checked == set(mapping), set(mapping) - checked
    if "--project-only" in sys.argv:
        print(f"F* checked {len(checked)} mapped results")
        sys.exit(0)
    subprocess.run(["make", "compare"], check=True)
    cases = re.findall(r"^(vpa_\w+) (\w+) (\w+) = (\w+)$",
                       Path("antt/src/ViewpointAdaptation.antt").read_text(), re.M)
    assert len(cases) == len(set(c[:3] for c in cases)) == 212
    test = Path(tmp, "Pico.Cases.fst")
    with test.open("w") as f:
        print("module Pico.Cases\nopen Pico.Syntax\nopen Pico.ViewpointAdaptation", file=f)
        for i, (op, x, y, z) in enumerate(cases):
            print(f"let case_{i} () : Lemma ({op} {x} {y} == {z}) = ()", file=f)
    subprocess.run(opts + [test.name], cwd=tmp, check=True)
print(f"F* checked {len(checked)} mapped results and {len(cases)} adaptation equations")
if "--measure" in sys.argv:
    with results.open("w") as f:
        csv.writer(f, lineterminator="\n").writerows(rows)
