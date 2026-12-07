"""Compare the actual ambient incidence row equivalences with forced line supports.
The restriction rank is computed on an independently generated 904-plane basis.
"""
import array
from collections import defaultdict
import contextlib
import hashlib
import io
import json
from pathlib import Path
import runpy
import sys

domain,roots,forced,mode=sys.argv[1:5]
assert len(sys.argv) in (5,6), 'usage: classify-host-row-equalities.py domain.u16 signed.txt compulsory.txt mode [verify-host-incidence.py]'
assert mode in ('initial','intersection','joint')
p=Path(__file__).resolve().parent
if len(sys.argv)==6:
    checker=Path(sys.argv[5])
else:
    checker=p/'verify-host-incidence.py'
    if not checker.is_file():
        root=next(a for a in p.parents if a.name=='w102')
        checker=root/'constructions/short-multiplicity-code/verify-host-incidence.py'
with contextlib.redirect_stdout(io.StringIO()):
    geom=runpy.run_path(str(checker))
N=2187;R=geom['reps'];pos={a:i for i,a in enumerate(R)}
neg=geom['neg'];plus=geom['plus'];plusrep=lambda a,b:min(plus(a,b),neg[plus(a,b)])
D=dict(tuple(map(int,l.split())) for l in Path(roots).read_text().splitlines())
H=dict(tuple(map(int,l.split())) for l in Path(forced).read_text().splitlines())
data=Path(domain).read_bytes();ids=array.array('H');ids.frombytes(data)
if sys.byteorder!='little':ids.byteswap()
assert len(ids)%13==0
occurrences=[array.array('I') for _ in R]
for j,i in enumerate(ids):occurrences[i].append(j//13)
actual=defaultdict(list)
for i,row in enumerate(occurrences):actual[row.tobytes()].append(R[i])
found=sorted(sorted(xs) for xs in actual.values() if len(xs)>1)
dad=list(range(N))
def root(x):
    while dad[x]!=x:
        dad[x]=dad[dad[x]];x=dad[x]
    return x
def unite(A):
    v=sorted(map(root,A))
    for i in v:dad[i]=v[0]
for a,s in D.items():
    if not s:continue
    arm={a,plusrep(a,s),plusrep(a,neg[s])}
    if mode=='joint':arm.add(min(s,neg[s]))
    unite(arm)
if mode!='initial':unite([a for a,kind in H.items() if kind])
model=defaultdict(list)
for i in R:model[root(i)].append(i)
pred=sorted(sorted(xs) for xs in model.values() if len(xs)>1)
assert all(all(occurrences[pos[i]]==occurrences[pos[xs[0]]] for i in xs[1:]) for xs in pred)
rows=geom['host_rows'];assert len(rows)==904
V=geom['Basis']()
for A in pred:
    for j in A[1:]:
        x=y=0
        for k,row in enumerate(rows):
            delta=((row>>pos[j])&1)-((row>>pos[A[0]])&1)
            if delta==1:x|=1<<k
            if delta==-1:y|=1<<k
        V.insert((x,y))
out=dict(mode=mode,domain_u16_sha256=hashlib.sha256(data).hexdigest(),universal_incidence_rank=904,
         number_of_possible_planes=len(ids)//13,mandatory_equality_classes=pred,
         actual_nontrivial_equal_rows=found,all_equalities_predicted=(found==pred),
         abstract_equalities=sum(len(A)-1 for A in pred),rank_of_restrictions_on_universal_code=len(V.rows),
         upper_bound_from_mandatory_equalities=904-len(V.rows))
print(json.dumps(out,separators=(',',':')))
