"""Recheck all Dafny declarations, finite adaptation cases and reviewed mappings on macOS."""
import csv
import hashlib
import os
import platform
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

root = Path(__file__).resolve().parents[1]
os.chdir(root)
exe = shutil.which('dafny')
version = subprocess.check_output([exe,'--version'],text=True).strip()
paths = sorted(Path('dafny').glob('*.dfy'))
cmd = [exe,'verify',*map(str,paths)]
def batches(output):
    print(output, flush=True)
    return int(re.search(r'finished with (\d+) verified, 0 errors',output)[1])

total = batches(subprocess.check_output(cmd,text=True))
measured = 0
subprocess.run(['make','compare'],check=True)
cases = re.findall(r'^(vpa_\w+) (\w+) (\w+) = (\w+)$',
                   Path('antt/src/ViewpointAdaptation.antt').read_text(), re.M)
assert len(set(row[:3] for row in cases)) == len(cases) == 212
with tempfile.TemporaryDirectory() as tmp:
    case = Path(tmp,'Cases.dfy')
    case.write_text('module Cases { import opened Pico import opened Syntax '
                    'import opened ViewpointAdaptation\nlemma AllCases()\n' +
                    ''.join(f'  ensures {fn}({x},{y}) == {z}\n' for fn,x,y,z in cases) + '{}\n}\n')
    subprocess.run(cmd+[str(case),'--filter-position=Cases.dfy'],check=True)

mapping = Path('spec/theorem-mapping.csv')
rows = list(csv.DictReader(mapping.open()))
results = Path('benchmarks/results.csv')
data = [r for r in csv.reader(results.open()) if r[0]!='Dafny']
seen = set()
for path in paths:
    src = path.read_text()
    assert not re.search(r'\b(assume|axiom|expect)\b|\{:\s*verify\s+false',src)
    mod = re.search(r'^module (\w+)',src)[1]
    names = re.findall(r'^  lemma (\w+)',src,re.M)
    seen.update(mod+'.'+name for name in names)
    mapped = [r['dafny'] for r in rows if r['dafny'].startswith(mod+'.')]
    assert set(mapped) <= seen
    defs = len(re.findall(r'^  (?:ghost )?(?:function|predicate|datatype|type) ',src,re.M))
    spec = proof = 0
    inside = body = False
    for line in src.splitlines():
        if not line.strip() or line.strip().startswith(('//','import ','module ')) or line=='}':
            continue
        if line.startswith('  lemma '):
            inside = True
        if inside and line.startswith('  {'):
            body = True
        if body:
            proof += 1
            if line.startswith('  }') or line.rstrip().endswith('}') and line.startswith('  {'):
                inside = body = False
        else:
            spec += 1
    with tempfile.TemporaryFile() as log:
        start = time.monotonic()
        pid = os.posix_spawn(exe,cmd+['--filter-position='+str(path)],os.environ,
                             file_actions=[(os.POSIX_SPAWN_DUP2,log.fileno(),1)])
        _,status,usage = os.wait4(pid,0)
        elapsed = time.monotonic()-start
        log.seek(0)
        output = log.read().decode()
        assert status==0, output
        print(path, flush=True)
        measured += batches(output)
    data.append(['Dafny',version,platform.machine(),path.stem,hashlib.sha256(src.encode()).hexdigest(),
                 spec,proof,defs,len(mapped),len(names)-len(mapped),round(elapsed,3),
                 usage.ru_maxrss,'Dafny / Boogie / Z3'])
assert measured == total, (measured,total)
assert all(not r['dafny'] or r['dafny'] in seen for r in rows)
with results.open('w') as f:
    csv.writer(f,lineterminator='\n').writerows(data)
