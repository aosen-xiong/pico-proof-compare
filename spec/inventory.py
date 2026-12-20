"""Run from repository root. Retain explicit port status across rescans."""
import csv
import re
import subprocess
from pathlib import Path
from graphlib import TopologicalSorter

root = Path('rocq')
sources = sorted(root.glob('*.v'))
deps = subprocess.check_output(['rocq','dep','-Q','.','',*[p.name for p in sources]],
                               cwd=root, text=True)
graph = {}
for line in deps.splitlines():
    name, rest = line.split(':',1)
    graph[name.split('.')[0]] = re.findall(r'\b(\w+)\.vo\b',rest)
assert set(TopologicalSorter(graph).static_order()) == {p.stem for p in sources}
with open('spec/dependencies.dot','w') as out:
    print('digraph PICO { // prerequisite -> consumer',file=out)
    for name, parents in graph.items():
        print(f'  {name};',file=out)
        for parent in parents:
            print(f'  {parent} -> {name};',file=out)
    print('}',file=out)

path = Path('spec/theorem-mapping.csv')
old = {}
if path.exists():
    with path.open() as f:
        for row in csv.DictReader(f):
            old[row['module'],row['name']] = row
systems = ['lean','antt','agda','isabelle','dafny','fstar']
rows = []
for p in sources:
    src = p.read_text()
    while '(*' in src:
        src, n = re.subn(r'\(\*(?:(?!\(\*|\*\))[\s\S])*\*\)',
                         lambda m:'\n'*m[0].count('\n'), src)
        assert n
    for m in re.finditer(r"^[ \t]*(Lemma|Theorem|Example|Corollary|Fact|Proposition|Remark)\s+([\w']+)",src,re.M):
        kind, name = m.groups()
        prev = old.get((p.stem,name),{})
        rows.append([p.stem,src.count('\n',0,m.start())+1,kind,name,
                     *(prev.get(s,'') for s in systems)])
assert len(set((r[0],r[3]) for r in rows)) == len(rows)
with path.open('w') as f:
    w = csv.writer(f,lineterminator='\n')
    w.writerow(['module','line','kind','name',*systems])
    w.writerows(rows)
print(len(graph),'modules,',len(rows),'named results')
