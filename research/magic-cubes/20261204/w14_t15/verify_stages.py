"""Replay the finite proof by closing the admitted finite subset under M times both generators."""
from collections import deque
from pathlib import Path
import numpy as np
here=Path(__file__).resolve().parent
rows={}
for line in (here/'native_tables.hex').read_text().splitlines():
    h=line.split();p,n,j,lam=map(int,h[:4]);bits=h[4].split(',')
    assert len(bits)==j and p not in rows
    direct=np.zeros(n*j,dtype=bool)
    for k,v in enumerate(bits):
        direct[k*n:(k+1)*n]=list(map(int,format(int(v,16),'0'+str(n)+'b')))
    rows[p]=(n,j,lam,direct)
def reduction(i,k,n,j,lam):
    return (i+lam*(k//j))%n+n*(k%j)
def eligible(p,M):
    n,j,lam,original=rows[p]
    ok=original.copy()
    pending=deque(np.flatnonzero(original))
    while pending:
        v=int(pending.popleft());i,k=v%n,v//n
        for id_ in (reduction(i+M,k,n,j,lam),reduction(i,k+M,n,j,lam)):
            if not ok[id_]:ok[id_]=True;pending.append(id_)
    return ok
old=1;current=[(0,0)]
for line in (here/'stages.tsv').read_text().splitlines():
    mod,*pr=map(int,line.split());q=mod//old;assert old*q==mod
    if old==1:
        vals=np.arange(mod**2,dtype=np.int64)
        for p in pr:
            ok=eligible(p,mod);n,j,lam,_=rows[p]
            vals=vals[ok[reduction(vals//mod,vals%mod,n,j,lam)]]
        current=[(int(i//mod),int(i%mod)) for i in vals]
    else:
        current=[(i+a*old,k+b*old) for i,k in current for a in range(q) for b in range(q)]
        for p in pr:
            ok=eligible(p,mod);n,j,lam,_=rows[p]
            current=[(i,k) for i,k in current if ok[reduction(i,k,n,j,lam)]]
    assert set(current)=={(0,0),(0,1),(1,0)}
    print('verified stage',mod,'primes',len(pr),'complete residue list',sorted(current),flush=True)
    old=mod
print('independent finite groups',len(rows),'admissions',sum(len(z[3]) for z in rows.values()),'final modulus',old)
