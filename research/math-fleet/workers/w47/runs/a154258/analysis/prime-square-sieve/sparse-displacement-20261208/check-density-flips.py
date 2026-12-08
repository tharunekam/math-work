"""Check the sign flips and all cross-level covariances on complete finite periods."""
from hashlib import sha256
from itertools import combinations
from math import lcm,isqrt
import json
import sys
from pathlib import Path

def val2(n):
    return (n & -n).bit_length()-1

def fibperiod(q):
    x,y=0,1;rows=[]
    while not rows or (x,y)!=(0,1):
        rows.append(x);x,y=y,(x+y)%q
    return rows

def program():
    levels=range(2,8)
    primes=[]
    for a in levels:
        q=next(q for q in range(7,20000) if q%5==2 and val2(q+1)==a and all(q%p for p in range(2,isqrt(q)+1)))
        primes.append(q)
    fs={q:fibperiod(q) for q in primes};checks=0;cov=0
    evidence=[]
    for power in (1,2):
        for d in range(-7,8):
            if d==0 or (power==2 and d%2):continue
            tables={}
            for q in primes:
                f=fs[q];L=len(f)
                v=[(f[(k+d)%L]**power-f[k]**power)%q for k in range(L)]
                shift=(q+1)//power
                assert all((v[k]+v[(k+shift)%L])%q==0 and v[k]==v[(k+2*shift)%L] for k in range(L))
                x=[pow(n,(q-1)//2,q) for n in v];x=[-1 if n==q-1 else n for n in x]
                assert set(x)<={-1,0,1}
                tables[q]=x;checks+=L
            for p,q in combinations(primes,2):
                x,y=tables[p],tables[q];T=lcm(len(x),len(y),3)
                covariance=[sum(x[k%len(x)]*y[k%len(y)] for k in range(r,T,3)) for r in range(3)]
                assert covariance==[0,0,0]
                cov+=T
                evidence.append([power,d,p,q,T,covariance])
    ans={"levels":list(levels),"primes":primes,"fibonacci_periods":{q:len(f) for q,f in fs.items()},
         "sign_flip_residues_checked":checks,"cross_products_checked":cov,
         "complete_pair_tables":len(evidence),"zero_covariances_by_index_class":3*len(evidence),
         "table_sha256":sha256(json.dumps(evidence,separators=(",",":")).encode()).hexdigest(),"exit":0}
    Path(sys.argv[1]).write_text(json.dumps(ans,indent=2)+"\n")
    print(json.dumps(ans),flush=True)
program()
