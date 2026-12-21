"""Measure Agda and active AnTT modules on macOS."""
import sys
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
modules = sorted(p.stem for p in Path('antt/src').glob('*.antt'))
systems = ['Agda'] if '--agda-only' in sys.argv else ['Agda', 'AnTT']
rows = [r for r in csv.reader(output.open()) if r[0] not in systems]
if 'AnTT' in systems:
    subprocess.run(['make','antt-native'],check=True)
else:
    modules = []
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
        defs = len(re.findall(r'^(?:(?:abbrev|unfoldable) (?:pub )?|(?:pub )?(?:data|record) )\w+', src, re.M))
    before = time.monotonic()
    pid = os.posix_spawn(cmd[0],cmd,os.environ)
    _,status,usage = os.wait4(pid,0)
    assert status == 0, path
    rows.append([system,version,platform.machine(),path.stem,hashlib.sha256(path.read_bytes()).hexdigest(),
                 spec,proof,defs,len(mapped),len(lemmas)-len(mapped),round(time.monotonic()-before,3),
                 usage.ru_maxrss,trust])

with tempfile.TemporaryDirectory() as tmp:
    for name,extra in [('Qualifiers',['sound','complete']),('Syntax',[]),('Subtyping',[]),
                       ('ViewpointAdaptation',[]),('Helpers',['lift','mapLength','last','old']),
                       ('Lookup','elim unique clash prefix-get parent-view nat-eq'.split()),
                       ('Typing','class-ok select search-member weaken-dom dispatch'.split()),
                       ('Refinement',('trans sym arity view-ro view-mut ro-up mut-up rb-down unview '
                                      'unbot bot-down middle transport-param down adapt-concrete '
                                      'transport-result mut-down imm-down fixed-bound trace-step start '
                                      'finish mut-shape imm-shape rdm-shape rdm-up shape-step shapes').split()),
                       ('StaticExamples',['creation']),('Runtime',['widen','unmap']),
                       ('Bigstep',('ref-unique no-ref read-slot typed-local rdm-read slot-qual read-value '
                                   'return-unique write-unique write-keeps-type write-heap').split()),
                       ('DynamicExamples',[]),
                       ('Reachability','cut map-length range-length range-member remove-one count dom-dec slot-dec within-dec bounded'.split()),
                       ('ReachExamples','two-hops cycle-edge unreachable dangling outside'.split()),('Properties',('selected ctor-wf def-eq refl≤ trans≤ longer project-get project-inv '
                                      'project-stable stable-this context map-index all-index all-build values '
                                      'live-values from-values extend-all extend-pairs snoc-head assign-value typed-sub').split()),
                       ('Dispatch','super-use adapt-agree return-rdm return-abs return-ro agree-at convert-args'.split()),
                       ('HeapChange',('by-eval by-append move-at move-typed move-all move-slot move-object move-config '
                                      'ordinary-target pass-rdm pass-abs pass-ro pass view-base pass-value slot-view '
                                      'heap-fit to-slot replace-slot heap-write updated-heap write-ext snoc-case heap-append '
                                      'created created-agrees init-one initialize creation-args this-ref').split()),
                       ('Preservation',('pass-list self-rdm pass-self static-frame declaring safe-scope call-result '
                                        'resume allowed-mode runtime-write forbidden write-safe').split()),
                       ('Confinement',('slot-dom outside update-origin snoc-origin too-big apart sealed-write sealed-new '
                                       'snoc-closed cons-closed returned-closed write-confined confine in-range').split()),
                       ('Immutable',('strict-mut scope-sub dynamic-scope guard-sub end-eq unchanged-write not-final '
                                     'write-mode distinct-write frozen-slot preserve-immutable').split()),
                       ('Labels',('tag-sub access lift-graph lower-graph tag-read tag-write env-lift env-update env-local '
                                  'mark-args read-view expr-mark ctx-after same-guards').split()),
                       ('LabelHeap',('adapt-id adapt-sub init-tag init-edge init-slots fresh-at old-at new-imm tag-color '
                                     'append-graph new-labels put-graph must-mut guard-mut write-labels').split()),
                       ('LabelCall',('argument-same indexed call-view argument-label nonmut imm-label enter-env call-ctx '
                                     'collapse post-sub post-bound post-refine post-view imm-bound lower-keeps call-env '
                                     'marked-result').split()),
                       ('LabelProof','old-dom compose-guards lift-guards narrow-mark preserve-labels'.split()),
                       ('ReadonlyState','member-index blank-graph blank-env protected-slot call-slot'.split()),
                       ('Pico',[])]:
        path = Path('agda',name+'.agda')
        target = Path(tmp,path.name)
        shutil.copyfile(path,target)
        names = [r['agda'].split('.')[1] for r in mapping if r['agda'].startswith(name+'.')]
        assert all(n+' :' in path.read_text() for n in names + extra)
        measure(path,[agda,'--safe','-i',tmp,str(target)],'Agda',version,'safe / builtins',names+extra)
for module in modules:
    path = Path('antt/src', module + '.antt')
    names = re.findall(r"^(?:pub )?([\w']+) +:",path.read_text(),re.M)
    measure(path,[antt,'check','--no-cache',str(path)],'AnTT','3237c14', 'macOS / new kernel / native nat',names)
with output.open('w') as f:
    csv.writer(f,lineterminator='\n').writerows(rows)
