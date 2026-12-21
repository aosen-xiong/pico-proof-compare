"""Audit a fresh Agda tree, separately from the timed build."""
import csv
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
os.chdir(root)
exe = os.environ.get("AGDA", "agda")
cmd = [exe, "--safe", "--double-check", "--no-libraries"]
public = {s for s in Path("rocq/scripts/public-theorems.txt").read_text().splitlines()
          if s and not s.startswith("#")}
with open("spec/theorem-mapping.csv") as file:
    mapped = {r["module"] + "." + r["name"]: r["agda"]
              for r in csv.DictReader(file) if r["agda"]}
contracts = Path("benchmarks/agda/Public.agda")
text = contracts.read_text()
gaps = {"PotentialCapability.successful_stmt_preserves_potential_history",
        "ProtectedFieldPreservation.successful_stmt_preserves_protected_field"}
if public - mapped.keys() != gaps or len(public) != 20:
    raise SystemExit("Review public manifest and audit contracts")
for key in public & mapped.keys():
    _, name = mapped[key].split(".")
    if f"-- {key}\ncheck-{name} :" not in text or f"check-{name} arg = Pico.{name} arg" not in text:
        raise SystemExit(f"Missing public check for {key}")

with tempfile.TemporaryDirectory() as directory:
    tmp = Path(directory)
    sources = {f.stem for f in Path("agda").glob("*.agda")}
    for module in sources:
        shutil.copyfile(Path("agda", module + ".agda"), tmp / (module + ".agda"))
    subprocess.run(cmd + ["--ignore-interfaces", "Pico.agda"], cwd=tmp, check=True)
    checked = {f.stem for f in tmp.glob("*.agdai")}
    if sources != checked or any(name.split(".")[0] not in checked for name in mapped.values()):
        raise SystemExit(f"Check module coverage, missing {sources - checked}")
    shutil.copy(contracts, tmp)
    subprocess.run(cmd + ["Public.agda"], cwd=tmp, check=True)
    print(f"Double-checked {len(checked)} modules and {len(public)-len(gaps)} public contracts")
    # Negative control: the old configuration cannot witness a local extension.
    source = tmp / "Preservation.agda"
    before = source.read_text()
    old = "preservation-pico w typ ev@(localS _) = preservation-local-ok w typ ev"
    if before.count(old) != 1:
        raise SystemExit("Update the negative control for the current proof")
    source.write_text(before.replace(old, "preservation-pico w typ ev@(localS _) = w"))
    (tmp / "Preservation.agdai").unlink()
    test = subprocess.run(cmd + ["Pico.agda"], cwd=tmp, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if not test.returncode or "Preservation.agda:" not in test.stdout or "[UnequalTerms]" not in test.stdout:
        raise SystemExit("Expected rejection of the incorrect proof\n" + test.stdout)
    print("Rejected the incorrect local-preservation proof in a temporary copy")
subprocess.run(["python3", "benchmarks/compare-agda.py"], check=True)
