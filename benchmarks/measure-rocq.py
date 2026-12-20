"""Measure the pinned reference in a disposable copy. Run after check.py on macOS."""
import csv
from graphlib import TopologicalSorter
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
rocq = shutil.which('rocq')
version = subprocess.check_output([rocq,'--version'],text=True).splitlines()[0]
manifest = (root / 'rocq/scripts/public-theorems.txt').read_text().splitlines()
mapping = list(csv.DictReader((root / 'spec/theorem-mapping.csv').open()))
rows = []
with tempfile.TemporaryDirectory() as tmp:
    os.chdir(tmp)
    for p in (root / 'rocq').glob('*.v'):
        shutil.copy(p,tmp)
    shutil.copy(root/'rocq/_RocqProject',tmp)
    shutil.copytree(root/'rocq/scripts','scripts')
    files = [Path(x) for x in Path('_RocqProject').read_text().splitlines() if x.endswith('.v')]
    assert set(files) == set(Path('.').glob('*.v'))
    graph = {p.stem: [] for p in files}
    for dep,consumer in re.findall(r'(\w+) -> (\w+);',(root/'spec/dependencies.dot').read_text()):
        graph[consumer].append(dep)
    files = [Path(mod+'.v') for mod in TopologicalSorter(graph).static_order()]
    for warm in [False,True]:
        for p in files:
            start = time.monotonic()
            pid = os.posix_spawn(rocq,[rocq,'compile','-Q','.','',str(p)],os.environ)
            _,status,usage = os.wait4(pid,0)
            assert status == 0, p
            elapsed = time.monotonic() - start
            if not warm:
                continue
            mod = p.stem
            decls = [r for r in mapping if r['module']==mod]
            compiled = {l.split()[-1] for l in p.with_suffix('.glob').read_text().splitlines()
                        if l.startswith('prf ')}
            assert compiled == {r['name'] for r in decls if r['kind']!='Example'}, mod
            src = p.read_text()
            while '(*' in src:
                src,n = re.subn(r'\(\*(?:(?!\(\*|\*\))[\s\S])*\*\)',
                                lambda m:'\n'*m[0].count('\n'),src)
                assert n
            defs = len(re.findall(r'^\s*(?:Definition|Fixpoint|Inductive|Record)\s+',src,re.M))
            spec = proof = 0
            inside = False
            for line in src.splitlines():
                line = line.strip()
                if not line or line.startswith(('From ','Require ','Import ','Export ','Global Hint ','Local Hint ')):
                    continue
                if re.search(r'\bProof(?: using)?\.',line):
                    inside = True
                if inside:
                    proof += 1
                else:
                    spec += 1
                if re.search(r'\b(?:Qed|Defined)\.',line):
                    inside = False
            mapped = sum(bool(r['lean']) for r in decls)
            public = sum(n.startswith(mod+'.') for n in manifest)
            rows.append(['Rocq',version,platform.machine(),mod,hashlib.sha256(p.read_bytes()).hexdigest(),
                         spec,proof,defs,mapped,len(decls)-mapped,round(elapsed,3),usage.ru_maxrss,
                         f'{public} public closed' if public else 'not individually audited'])
            print(mod,round(elapsed,3),flush=True)
    for script in ['check-no-axioms-admits.py','check-public-assumptions.py']:
        subprocess.run(['python3','scripts/'+script,'.'],check=True)
    os.chdir(root)
results = root/'benchmarks/results.csv'
with results.open() as f:
    prior = list(csv.reader(f))
with results.open('w') as f:
    writer = csv.writer(f,lineterminator='\n')
    writer.writerows([row for row in prior if row[0]!='Rocq'] + rows)
