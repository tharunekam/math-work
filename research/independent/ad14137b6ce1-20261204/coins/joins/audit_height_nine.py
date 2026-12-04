"""Replay h9 with a separate two-dimensional budget encoding."""
import json
from math import comb,isqrt
from fractions import Fraction as F
from pathlib import Path
from audit_height_eight import use_budget
import audit_h7_integration as grid
from finite_height_seven import rooms
from finite_bins import dual_bound,histogram
from wide_bin_moments import moments

p=Path(__file__).resolve().parent
def read(file):
    return json.loads((p/file).read_bytes())
R=rooms()
def merge(q,ds):
    for j,v in ds.items():
        j=int(j)
        R[q][j]=min(R[q].get(j,F(9)),F(v))
for q,ds in read('../lower-tail/separated-lower-rooms.json')['room'].items():
    if int(q) in R:
        merge(int(q),ds)
merge(3,read('../archive/resume-basis/height3-exact-rooms.json')['room'])
R[7]={int(j):F(r['room']) for j,r in read('height-seven-receipt.json')['rooms'].items()}
r8=read('height-eight-receipt.json')['rows']
merge(7,{j:r['room'] for j,r in r8['7'].items()})
R[8]={int(j):F(r['room']) for j,r in r8['8'].items()}
def lower(q,j):
    if q<=2:return F(0)
    base=R[q][min(j,max(R[q]))] if j>=min(R[q]) else F(9)
    return min(base,F(3,64)) if 64*q<=7*j else base
for q in range(3,9):
    assert all(lower(q,j+1)<=lower(q,j) for j in range(min(R[q]),150))
h=9
use_budget(8)
future=F(3,64)
total=0
rows=read('height-nine-receipt.json')['rows']['9']
for s in range(82,27,-1):
    row=rows[str(s)]
    B=1<<s
    W=int(row['W'])
    if row['kind']=='fingerprint':
        M=sum((9-i)*comb(s,i) for i in range(9))
        assert W==(4**17-1)//3+2*M*M+1
        reserve=F(0)
    else:
        l,w=row['l'],row['w']
        if row['kind']=='allcaps':
            caps=((8,8),)*l
            reserve=F(1<<(l+1),B)+max(lower(q,s-l+q-1) for q in range(3,9))
        else:
            assert row['kind']=='prefix'
            reserve=F(row['reserve'])
            cs=[]
            for e in reversed(range(l)):
                v=[]
                for terminal in (1,0):
                    lim=F(1<<(l+terminal),B)
                    flags=[q<=s-e and (q<=2 or lim+lower(q,s-e)<reserve) for q in range(1,9)]
                    v.append(next((i for i,ok in enumerate(flags) if not ok),8))
                cs.append(tuple(v))
            caps=tuple(cs)
        bad=grid.bad_count(caps)
        assert bad==row['bad']
        first,second=moments(s,8,l,w)
        bound=min(first+isqrt(4*bad*second),dual_bound(histogram(s,8,l,w),bad))
        assert bound==int(row['upper'])<W
        total+=1
    future=F(W+512,B)+max(future,reserve,max(lower(q,s-8+q) for q in range(3,9)))
    assert F(row['room'])==future,s
assert future==F(8520460270559,8796093022208)<F(98,100)
print(f'{total} caps matched the 81-budget encoding; all 55 h9 room rows verified.')
