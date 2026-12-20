"""Check Agda reduction on the finite equations validated against Rocq."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
os.chdir(root)
subprocess.run(['make', 'compare'], check=True)
local = root / '.tools/bin/agda'
exe = os.environ.get('AGDA', str(local) if local.exists() else 'agda')
os.environ['XDG_DATA_HOME'] = str(root / '.tools/data')
rows = re.findall(r'^(vpa_\w+) (\w+) (\w+) = (\w+)$',
                  Path('antt/src/ViewpointAdaptation.antt').read_text(), re.M)
assert len(rows) == len(set(row[:3] for row in rows)) == 212

def constructor(x):
    name, _, suffix = x.partition('_')
    return name.lower() + suffix.upper()

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp, 'Cases.agda')
    with path.open('w') as f:
        print('module Cases where\nopen import Pico', file=f)
        for i, (name, x, y, z) in enumerate(rows):
            print(f'case{i} : {name.replace("_", "-")} {constructor(x)} {constructor(y)} ≡ {constructor(z)}', file=f)
            print(f'case{i} = refl', file=f)
    subprocess.run([exe, '--safe', '-i', tmp, '-i', str(root / 'agda'), str(path)], cwd=tmp, check=True)
print(f'Agda checked {len(rows)} equations')
