"""Check each concrete AnTT adaptation equation by reduction in Rocq and Lean."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
source = (root / 'antt/src/ViewpointAdaptation.antt').read_text()
rows = re.findall(r'^(vpa_\w+) (\w+) (\w+) = (\w+)$',source,re.M)
assert len(rows) == len(set(row[:3] for row in rows)) == 212
subprocess.run(['make','compare','lean'],cwd=root,check=True)
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    for mod in ['Syntax','ViewpointAdaptation']:
        shutil.copy(root / 'rocq' / (mod+'.v'),work)
        subprocess.run(['rocq','compile',mod+'.v'],cwd=work,check=True)
    (work / 'Cases.v').write_text('Require Import Syntax ViewpointAdaptation.\n' + ''.join(
        f'Example case{i} : {fn} {x} {y} = {z}. Proof. reflexivity. Qed.\n'
        for i,(fn,x,y,z) in enumerate(rows)))
    subprocess.run(['rocq','compile','Cases.v'],cwd=work,check=True)
    (work / 'Cases.lean').write_text('import Pico.ViewpointAdaptation\nopen Pico\n' + ''.join(
        f'example : {fn} .{x} .{y} = .{z} := rfl\n' for fn,x,y,z in rows))
    subprocess.run(['lake','env','lean',str(work / 'Cases.lean')],cwd=root/'lean',check=True)
print(f'Both native verifiers accepted all {len(rows)} adaptation equations.')
