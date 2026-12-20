"""Recheck reviewed Lean mappings. Run from the repository root on macOS."""
import csv, os, re, subprocess, tempfile, time, hashlib, platform
from pathlib import Path

rows = list(csv.DictReader(open('spec/theorem-mapping.csv')))
modules = ['Syntax','Helpers','ViewpointAdaptation','Subtyping','Typing','Reachability','Bigstep','Properties','Preservation','WFNOMutationEXP','ConcreteState','AbstractStatePreservation','ConcreteStatePreservation',
           'FrameColors','ReadonlyHelper','ReadonlyNoMutation','ReadonlyStatePreservation',
           'TransitiveStatePreservation']
os.chdir('lean')
subprocess.run(['lake','build'],check=True)
env = dict(os.environ, LEAN_PATH=str(Path('.lake/build/lib/lean').resolve()))
lean = subprocess.check_output(['elan','which','lean'],text=True).strip()
results = []
for mod in modules:
    path = Path('Pico',mod+'.lean')
    src = path.read_text()
    names = re.findall(r"^(?:theorem|def) ([\w.']+)",src,re.M)
    mapped = [r['lean'].split('.')[-1] for r in rows if r['module']==mod and r['lean']]
    assert set(mapped) <= set(names), mod
    assert all(r['lean'] == 'Pico.'+r['name'] for r in rows if r['module']==mod), mod
    theorems = re.findall(r"^theorem ([\w.']+)",src,re.M)
    names = [n for n in names if n in mapped or n in theorems or n.endswith("_dec")]
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',src)
    with tempfile.TemporaryDirectory() as tmp:
        audit = Path(tmp,'Audit.lean')
        ns = 'Pico.Palette' if mod == 'FrameColors' else 'Pico'
        audit.write_text(f'import Pico.{mod}\n'+''.join(f'#print axioms {ns}.{n}\n' for n in names))
        out = subprocess.check_output([lean,str(audit)],env=env,text=True)
        assert out.count('axioms') == len(names), out
        axioms = {x.strip() for group in re.findall(r'\[(.*?)\]',out,re.S) for x in group.split(',')}
        assert axioms <= {'propext','Classical.choice','Quot.sound'}, out
    start = time.monotonic()
    pid = os.posix_spawn(lean,[lean,str(path)],env)
    _, status, usage = os.wait4(pid,0)
    assert status == 0
    elapsed = time.monotonic()-start
    spec = proof = 0
    inproof = theorem = False
    for line in src.splitlines():
        if not line.startswith(' '):
            inproof = theorem = False
        if not line.strip() or line.startswith(('import ','namespace ','open ','end ','--')):
            continue
        if not inproof:
            spec += 1
        if inproof or (':=' in line and theorem):
            proof += 1
        if line.startswith('theorem '):
            theorem = True
        if theorem and ':=' in line:
            inproof, theorem = True, False
    defs = len(re.findall(r'^(?:def|abbrev|inductive|structure) ',src,re.M))
    results.append(['Lean',Path('lean-toolchain').read_text().strip(),platform.machine(),mod,
                    hashlib.sha256(src.encode()).hexdigest(),spec,proof,defs,len(mapped),
                    len(names)-len(mapped),round(elapsed,3),usage.ru_maxrss,' '.join(sorted(axioms))])
with open('../benchmarks/results.csv','w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow('system toolchain arch module sha256 spec_loc proof_loc definitions mapped auxiliary warm_seconds peak_rss_bytes axioms'.split())
    w.writerows(results)
