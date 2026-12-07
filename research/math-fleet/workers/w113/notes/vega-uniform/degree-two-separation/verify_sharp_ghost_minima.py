"""Exact half minimum for every proper integer blow-up in the sharp 3/10 family."""
from collections import Counter
import hashlib,json
from pathlib import Path
from verify_sharp_ghosts import graph

ROOT=Path(__file__).resolve().parent

def masks(adjacency):
    rows=[]
    for m in range(1<<10):
        ids=tuple(j for j in range(10) if m>>j&1)
        d=tuple((r&m).bit_count() for r in adjacency)
        rows.append((m,ids,sum(d[j] for j in ids)//2,d))
    return rows

def main():
    M=graph()
    pp=[sum(1<<j for j in M[i] if j<10) for i in range(10)]
    hh=[sum(1<<(j-10) for j in M[10+i] if j>=10) for i in range(10)]
    ph=[sum(1<<(j-10) for j in M[i] if j>=10) for i in range(10)]
    P=masks(pp)
    H=[(m,j,c,tuple((a&m).bit_count() for a in ph)) for m,j,c,_ in masks(hh)]
    J=[[] for _ in range(11)]
    for rec in H:
        J[len(rec[1])].append(rec)
    coeff=Counter();small=[]
    for k in range(1,6):
        high=5*(k+1);minimum=None;count=0;best=None
        for mask,t,a,d in P:
            r0=high-len(t)*k
            for b in range(max(0,r0-k),min(10,r0)+1):
                rem=r0-b
                for hb,j,c,h in J[b]:
                    e=k*k*a+k*sum(h[i] for i in t)+c
                    pivots=(None,) if rem==0 else tuple(i for i in range(10) if not mask>>i&1)
                    for p in pivots:
                        val=e if p is None else e+rem*(k*d[p]+h[p])
                        count+=1
                        if minimum is None or val<minimum:minimum=val;best=[mask,hb,p,rem]
        assert minimum==2*k*k+2*k+2
        small.append(dict(k=k,minimum=minimum,policies=count,attaining=[*best]))
    for mask,t,a,d in P:
        if len(t)!=5:continue
        for hb,j,c,h in H:
            r=5-len(j)
            cross=sum(h[i] for i in t)
            pivots=(None,) if r==0 else (tuple(i for i in range(10) if not mask>>i&1) if r>0 else t)
            for p in pivots:
                b=cross if p is None else cross+r*d[p]
                e=c if p is None else c+r*h[p]
                coeff[a,b,e]+=1
    assert sum(coeff.values())==1036224 and len(coeff)==380
    transformed=[(36*(a-2)+6*(b-2)+c-2,12*(a-2)+b-2,a-2) for a,b,c in coeff]
    assert all(min(v)>=0 for v in transformed)
    assert tuple(min(v[j] for v in transformed) for j in range(3))==(0,0,0)
    assert (2,2,2) in coeff
    rows=sorted([a,b,c,m] for (a,b,c),m in coeff.items())
    return dict(formula="2k^2+2k+2",range="all positive integers k",small=small,
        stable_from=6,policies=sum(coeff.values()),distinct_polynomials=len(coeff),minimum_shifted_coefficients=[0,0,0],
        coefficient_census_sha256=hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),
        coefficient_census=rows,input_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in
            [Path(__file__),ROOT/'verify_sharp_ghosts.py']})

if __name__=='__main__':
    print(json.dumps(main(),sort_keys=True,separators=(',',':')))
