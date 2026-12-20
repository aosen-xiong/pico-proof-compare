"""Compare every finite viewpoint-adaptation equation against the pinned Rocq source."""
import re, sys
from pathlib import Path
source=Path(sys.argv[1]).read_text()
port=Path(__file__).with_name('src').joinpath('ViewpointAdaptation.antt').read_text()
source=re.sub(r'\(\*.*?\*\)','',source,flags=re.S)
enumerations={
    'q':['Mut','Imm','RDM','RO','Lost','Bot'],
    'q_f':['Mut_f','Imm_f','RDM_f','RO_f'],
    'q_c':['Mut_c','Imm_c','RDM_c'],
    'q_r':['Mut_r','Imm_r'],
    'a':['Assignable','Final','RDA'],
}
n=0
for name,t1,t2,clauses in re.findall(
    r'Definition\s+(\w+)\s+\(q1\s*:\s*(\w+)\)\s*\((?:q2|a1)\s*:\s*(\w+)\)\s*:\s*\w+\s*:=\s*match q1, (?:q2|a1) with(.*?)end\.',source,re.S):
    rules=re.findall(r'\|\s*(\w+)\s*,\s*(\w+)\s*=>\s*(\w+)',clauses)
    rows=re.findall(r'^'+name+r' (\w+) (\w+) = (\w+)$',port,re.M)
    assert {(x,y) for x,y,z in rows}=={(x,y) for x in enumerations[t1] for y in enumerations[t2]},name
    assert len(rows)==len(enumerations[t1])*len(enumerations[t2]), name
    for x,y,z in rows:
        for p,q,r in rules:
            if (p in ['_', 'q1'] or p==x) and (q in ['_', 'q2','a1'] or q==y):
                assert {'q1':x,'q2':y,'a1':y}.get(r,r)==z,(name,x,y,z,r)
                n+=1
                break
        else: raise Exception((name,x,y))
    print(name,len(rows))
assert n==212,n
print('Total matching rows:',n)
