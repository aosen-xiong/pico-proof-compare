"""Replay Rocq-validated finite equations in a fresh Isabelle session."""
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
os.chdir(root)
subprocess.run(['make', 'compare'], check=True)
rows = re.findall(r'^(vpa_\w+) (\w+) (\w+) = (\w+)$',
                  Path('antt/src/ViewpointAdaptation.antt').read_text(), re.M)
assert len(rows) == len(set(row[:3] for row in rows)) == 212
exe = os.environ.get('ISABELLE', 'isabelle')


def ctor(s):
    return s + 'Q' if s in ('Mut', 'Imm', 'RDM', 'RO', 'Lost', 'Bot') else s


with tempfile.TemporaryDirectory() as tmp:
    for src in Path('isabelle').glob('*.thy'):
        shutil.copy(src, tmp)
    Path(tmp, 'ROOT').write_text('session PicoCases = HOL +\n  theories Cases\n')
    with Path(tmp, 'Cases.thy').open('w') as f:
        print('theory Cases imports ViewpointAdaptation begin', file=f)
        for i, (name, x, y, z) in enumerate(rows):
            print(f'lemma test_{i}: "{name} {ctor(x)} {ctor(y)} = {ctor(z)}" by (simp add: vpa_defs)', file=f)
        print('end', file=f)
    subprocess.run([exe, 'build', '-c', '-D', tmp], check=True)
print('Isabelle checked 212 equations')
