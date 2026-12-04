"""Exact CRT sieve on multiples of (1,0) for the singular z=-1/3 slice."""
import argparse
import gzip
import json
from collections import Counter
from math import gcd,lcm
from pathlib import Path
from sympy import primerange

def local(p):
    """E: y²+y=x³−1. Add P=(1,0). Return the exact period and allowed residues."""
    C={i**3%p for i in range(p)}
    inv3=pow(3,-1,p)
    ok=[inv3 in C and 10*inv3%p in C]# leading coefficients at the infinity place
    pt=(1,0)
    while pt is not None:
        x,y=pt
        u=pow(x,3,p)
        ok.append((u+2)*inv3%p in C and (10*u-7)*inv3%p in C)
        if x==1:
            if y==p-1: pt=None; continue
            assert y==0
            slope=3
        else:
            slope=(y*pow(x-1,-1,p))%p
        nx=(slope*slope-x-1)%p
        ny=(slope*(1-nx)-1)%p
        pt=(nx,ny)
    assert ok[1] and all(ok[n]==ok[-n] for n in range(1,len(ok)))
    return ok

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--pmax',type=int,default=9000)
    ap.add_argument('--cap',type=int,default=2000)
    ap.add_argument('--max-factor',type=int,default=60)
    ap.add_argument('--report',required=True)
    args=ap.parse_args()
    constraints=[]
    for p in primerange(7,args.pmax+1):
        if p%3!=1: continue
        ok=local(int(p))
        constraints.append((int(p),len(ok),ok))
    M,R=1,[0]; steps=[]; used=set()
    # Include every newly applicable prime, and score candidate period extensions by live residues.
    while True:
        factors={m//gcd(M,m) for p,m,ok in constraints if p not in used}
        choices=[]
        for step in sorted(factors):
            if step>args.max_factor or len(R)*step>args.cap: continue
            N=M*step
            filters=[(p,m,ok) for p,m,ok in constraints if p not in used and N%m==0]
            if not filters:continue
            filters.sort(key=lambda row:sum(row[2])/row[1])
            new=[x+M*k for x in R for k in range(step) if all(ok[(x+M*k)%m] for p,m,ok in filters)]
            if not new:raise AssertionError('lost trivial ±1')
            # Strong preference for preserving exactly +/-1, then maximize multiplicative gain per survivor.
            score=(len(new)==2,step*len(R)/len(new),-len(new),len(filters))
            choices.append((score,N,new,filters))
        if not choices:break
        score,M,R,filters=max(choices,key=lambda x:x[0])
        used.update(p for p,m,o in filters)
        row={'period':str(M),'residues':len(R),'primes':[p for p,m,o in filters]}
        steps.append(row)
        print('period digits',len(str(M)),'classes',len(R),'new primes',len(filters),flush=True)
    near=sorted(min(x,M-x) for x in set(R) if x not in (1,M-1))
    bound=near[0]-1 if near else M-2
    report={'prime_bound':args.pmax,'modulus':str(M),'residues':list(map(str,sorted(R))),
        'prime_count':len(used),'max_excluded_absolute_index_except_one':str(bound),'steps':steps}
    Path(args.report).write_text(json.dumps(report,indent=1)+'\n')
    print('finished modulus',M,'surviving classes',len(R),'no index 2 through',bound,flush=True)

if __name__=='__main__':main()
