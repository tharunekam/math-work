"""Exact finite encoding of minimum-variance star edge optima with D>0.

MILP infeasibility without an independently replayed certificate is not a
mathematical exclusion. A positive witness is exported for a separate direct
finite verifier. This searches a stronger local class than earlier examples.
"""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json,time,sys
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix

ROOT=Path(__file__).resolve().parent

def solve(n,seconds):
    N=1<<n
    edges=[(v,v^(1<<i)) for v in range(N) for i in range(n) if not v&(1<<i)]
    ei={e:k for k,e in enumerate(edges)}
    def edge(v,i):return ei[tuple(sorted((v,v^(1<<i))))]
    pairs=list(combinations(range(n),2))
    wedges=[(v,i,j) for v in range(N) for i,j in pairs]
    wi={w:len(edges)+k for k,w in enumerate(wedges)}
    count=len(edges)+len(wedges)
    data=[];rowidx=[];colidx=[];lower=[];upper=[]
    def row(coeff,lo=-np.inf,hi=np.inf):
        k=len(lower)
        for j,c in coeff.items():
            if c:data.append(c);rowidx.append(k);colidx.append(j)
        lower.append(lo);upper.append(hi)
    for v,i,j in wedges:
        w=wi[v,i,j];a=edge(v,i);b=edge(v,j)
        row({w:1,a:-1},hi=0);row({w:1,b:-1},hi=0)
        row({w:1,a:-1,b:-1},lo=-1)
    squares=[]
    for i,j in pairs:
        for v in range(N):
            if v&((1<<i)|(1<<j)):continue
            sq=[edge(v,i),edge(v,j),edge(v^(1<<i),j),edge(v^(1<<j),i)]
            squares.append(sq);row({e:1 for e in sq},hi=3)
    # Any positive-defect graph has an empty coordinate square, which can
    # be translated and coordinate-permuted to this one.
    for e in [edge(0,0),edge(0,1),edge(1,1),edge(2,0)]:row({e:1},hi=0)
    C=len(squares)
    row({**{e:-(n-1)for e in range(len(edges))},
         **{w:1 for w in range(len(edges),count)}},lo=1-C)
    row({e:1 for e in range(len(edges))},lo=len(edges)//2+1)

    M=4*n*n+1
    B=M*n+4*n*n
    for v in range(N):
        for take in range(1<<n):
            size=take.bit_count()
            coeff={edge(v,i):M-2 for i in range(n)}
            def inc(key,val):coeff[key]=coeff.get(key,0)+val
            for i in range(n):
                if(take>>i)&1:
                    for j in range(n):
                        if j!=i:inc(edge(v^(1<<i),j),2)
            for i,j in pairs:inc(wi[v,i,j],-2)
            for i in range(n):
                for j in range(n):
                    if j==i:continue
                    a,b=sorted((i,j));inc(wi[v^(1<<i),a,b],-2)
            for i,j in pairs:
                if(take>>i)&1 and(take>>j)&1:
                    inc(wi[v^(1<<i)^(1<<j),i,j],B)
            row(coeff,lo=M*size-size*size-size)

    A=coo_matrix((np.array(data,dtype=float),(rowidx,colidx)),shape=(len(lower),count)).tocsc()
    objective=np.zeros(count)
    # Seek high edge count; a positive D is already required.
    objective[:len(edges)]=-1
    start=time.monotonic()
    result=milp(objective,integrality=np.ones(count),bounds=Bounds(0,1),
                constraints=LinearConstraint(A,lower,upper),options={'time_limit':seconds})
    receipt={'n':n,'variables':count,'constraints':len(lower),'matrix_nonzeros':len(data),
             'time_limit_seconds':seconds,'seconds':time.monotonic()-start,
             'status':int(result.status),'message':result.message,
             'objective':result.fun,'mip_gap':getattr(result,'mip_gap',None),
             'M':M,'B':B,'scope':'Exact fixed-dimension local-normalization search; solver-only nonexistence is not certified.'}
    if result.x is not None:
        rounded=np.rint(result.x).astype(np.int64)
        vals=A@rounded
        assert np.all(vals>=np.asarray(lower)-1e-6) and np.all(vals<=np.asarray(upper)+1e-6)
        chosen=[edges[e]for e in range(len(edges))if rounded[e]]
        degrees=[sum(v in e for e in chosen)for v in range(N)]
        D=(sum(d*d for d in degrees)-2*n*len(chosen)+2*C)//2
        receipt.update({'edges':len(chosen),'D':D,'degrees':dict(Counter(degrees))})
        out={'summary':{'n':n,'edges':len(chosen),'D':D},'edges':chosen}
        (ROOT/f'minvar-milp-q{n}-positive-D.json').write_text(json.dumps(out,indent=2)+'\n')
    (ROOT/f'minvar-milp-q{n}-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)

if __name__=='__main__':solve(int(sys.argv[1]),float(sys.argv[2]))
