"""Generate an exact terminal pair-cover dual for the observed prefix.
LP proposes weights, all accepted inequalities are checked as Python integers.
"""
import re,json
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
pts=[(a,b,c) for a in range(3) for b in range(3) for c in range(3) if (a or b or c)==1]
def det(a,b,c):return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]))%3
pg=[];ex=[]
for m in range(8192):
    if m.bit_count()==3:(ex if det(*[pts[i] for i in range(13) if m>>i&1]) else pg).append(m)
pairs=[m for m in range(8192) if m.bit_count()==2]
fours=[m for m in range(8192) if m.bit_count()==4]
assert (len(pg),len(ex),len(pairs),len(fours))==(52,234,78,715)
line=Path('terminal.stdout').read_text().splitlines()[0]
m=re.fullmatch(r'TERMINAL missing=(\d+) extras=([\d,]+),',line);assert m
d=int(m[1]);chosen=list(map(int,m[2].split(',')));assert d.bit_count()==12 and len(chosen)==len(set(chosen))==17 and all(t in ex for t in chosen)
retained=[t for i,t in enumerate(pg) if not d>>i&1]+chosen
rows=[f for f in fours if not any(t&f==t for t in retained)]
A=np.array([[int(p&f==p) for f in rows] for p in pairs],dtype=np.int64)
sol=linprog(-np.ones(len(rows)),A_ub=A,b_ub=np.ones(len(pairs)),bounds=(0,None),method='highs')
print('rows',len(rows),'LP status',sol.status,'objective',-sol.fun if sol.success else None)
if sol.success:
    for scale in list(range(1,256))+[512,1024,4096,1000000]:
        w=list(map(int,np.rint(np.maximum(sol.x,0)*scale)))
        b=max(sum(x for f,x in zip(rows,w) if p&f==p) for p in pairs)
        if sum(w)>12*b:
            assert all(x>=0 for x in w) and all(sum(x for f,x in zip(rows,w) if p&f==p)<=b for p in pairs)
            cert=dict(seed=d,extras=chosen,rows=[f for f,x in zip(rows,w) if x],weights=[x for x in w if x],bound=b,weight_sum=sum(w))
            print(json.dumps(cert,separators=(',',':')))
            Path('twelve-link-cert.json').write_text(json.dumps(cert,separators=(',',':'))+'\n');break
    else:print('No integral certificate found; no exclusion claimed from this LP')
