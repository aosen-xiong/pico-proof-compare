"""Measure Agda and active AnTT modules on macOS."""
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
os.environ['XDG_DATA_HOME'] = str(root / '.tools/data')
os.environ['PATH'] = str(root / '.tools/bin') + os.pathsep + os.environ['PATH']
mapping = list(csv.DictReader(open('spec/theorem-mapping.csv')))
output = Path('benchmarks/results.csv')
modules = ("Override", "Frames", "Calls", "Locals", "Extension", "Writes",
           "Allocation", "Returns", "Preservation", "Strict", "Immutable")
rows = [r for r in csv.reader(output.open()) if r[0] != 'Agda' and (r[0] != 'AnTT' or r[3] not in modules)]
subprocess.run(['make','antt-native'],check=True)
subprocess.run(['python3','benchmarks/compare-agda.py'],check=True)
agda = shutil.which('agda')
antt = shutil.which('antt')
version = subprocess.check_output([agda,'--numeric-version'],text=True).strip()

def measure(path, cmd, system, version, trust, lemmas):
    src = path.read_text()
    mapped = [r[system.lower()].split('.')[1] for r in mapping
              if r[system.lower()].startswith(path.stem+'.')]
    assert set(mapped) <= set(lemmas), mapped
    spec = proof = 0
    proving = False
    for line in src.splitlines():
        if not line.strip() or line.startswith(('--','open import','module ','from ')):
            continue
        if line[0].isalpha():
            proving = line.split()[0] in lemmas and ' :' not in line.split('=')[0]
        if proving:
            proof += 1
        else:
            spec += 1
    defs = 0
    for line in src.splitlines():
        if line.startswith(('record ', 'data ')):
            defs += 1
        elif line and not line[0].isspace() and ' :' in line and not line.startswith(('open ', '--')):
            lhs = line.split(' :',1)[0]
            if '=' not in lhs and lhs.split()[0] not in lemmas:
                defs += len(lhs.split())
    if system == 'AnTT':
        defs = len(re.findall(r'^abbrev (?:pub )?\w+ :', src, re.M))
    before = time.monotonic()
    pid = os.posix_spawn(cmd[0],cmd,os.environ)
    _,status,usage = os.wait4(pid,0)
    assert status == 0, path
    rows.append([system,version,platform.machine(),path.stem,hashlib.sha256(path.read_bytes()).hexdigest(),
                 spec,proof,defs,len(mapped),len(lemmas)-len(mapped),round(time.monotonic()-before,3),
                 usage.ru_maxrss,trust])

with tempfile.TemporaryDirectory() as tmp:
    for name,extra in [('Qualifiers',['sound','complete']),('Syntax',[]),('Subtyping',[]),
                       ('ViewpointAdaptation',[]),('Helpers',['lift','mapLength','last','old'])]:
        path = Path('agda',name+'.agda')
        target = Path(tmp,path.name)
        shutil.copyfile(path,target)
        names = [r['agda'].split('.')[1] for r in mapping if r['agda'].startswith(name+'.')]
        assert all(n+' :' in path.read_text() for n in names)
        measure(path,[agda,'--safe','-i',tmp,str(target)],'Agda',version,'safe / builtins',names+extra)
for module in modules:
    path = Path('antt/src', module + '.antt')
    names = re.findall(r'^(?:pub )?(\w+) :',path.read_text(),re.M)
    measure(path,[antt,'check','--no-cache',str(path)],'AnTT','3237c14', 'macOS / new kernel / native nat',names)
with output.open('w') as f:
    csv.writer(f,lineterminator='\n').writerows(rows)
