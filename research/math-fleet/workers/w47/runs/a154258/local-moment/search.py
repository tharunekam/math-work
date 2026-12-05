"""Find residue classes with small exact local first-moment constants at a fixed Fibonacci period."""
import argparse
import json
from fractions import Fraction
from math import gcd, prod, log, sqrt
from pathlib import Path
import numpy as np

def orbit(q,t):
    a,b=0,1
    out=[]
    for _ in range(t):
        out.append(a)
        a,b=b,(a+b)%q
    assert (a,b)==(0,1)
    return np.array(out,dtype=np.int64)

def search(t,primes,parity,restarts):
    fib=orbit(2,t)
    si,ti=np.nonzero((fib[:,None]+fib[None,:])%2!=parity)
    admissible=(fib[si]!=0)|(fib[ti]!=0)
    si,ti=si[admissible],ti[admissible]
    shifts=[]
    labels=[]
    for p in primes:
        row=orbit(p,t)
        squares=np.array([pow(int(a),2,p) for a in row],dtype=np.int64)
        label,inverse=np.unique((row[si]+squares[ti])%p,return_inverse=True)
        labels.append(label)
        shifts.append(inverse.astype(np.int32))
    rg=np.random.default_rng(154258+parity)
    best=None
    for _ in range(restarts):
        residues=[int(rg.integers(len(label))) for label in labels]
        hits=np.array(sum((r==sh).astype(np.int16) for r,sh in zip(residues,shifts)),dtype=np.int16)
        for epoch in range(50):
            prior=int(np.sum(hits==0))
            for i in rg.permutation(len(primes)):
                q=primes[i];sh=shifts[i]
                hits-=sh==residues[i]
                weights=np.bincount(sh[hits==0],minlength=len(labels[i]))
                ns=np.flatnonzero(weights==weights.max())
                r=int(ns[0]) if epoch>4 else int(rg.choice(ns))
                hits+=sh==r
                residues[i]=r
            count=int(np.sum(hits==0))
            if count==prior and epoch>4: break
        if best is None or count<best[0]:best=(count,list(residues))
    count,residues=best
    residues=[int(labels[i][r]) for i,r in enumerate(residues)]
    ps=[2]+primes
    vals=[parity]+residues
    M=prod(ps);phi=prod(p-1 for p in ps)
    r=sum(v*(M//p)*pow(M//p,-1,p) for v,p in zip(vals,ps))%M
    ratio=Fraction(M*count,2*t*t*phi)
    return dict(period=t,primes=ps,modulus=M,parity=parity,residue=r,residues=vals,C=count,
                rational_factor=[ratio.numerator,ratio.denominator],
                coefficient=float(ratio)/log((1+sqrt(5))/2)**2)

if __name__=="__main__":
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("parity",type=int);arg.add_argument("--starts",type=int,default=60)
    arg.add_argument("--period",type=int,default=120)
    arg.add_argument("--prime-limit",type=int,default=100000)
    arg.add_argument("--factor-list",type=Path)
    a=arg.parse_args()
    primes=[]
    if a.factor_list:
        candidates=[p for p in json.loads(a.factor_list.read_text())[str(a.period)] if p<2**62]
    else:
        candidates=range(3,a.prime_limit+1,2)
    for p in candidates:
        if not a.factor_list and any(p%d==0 for d in range(3,1+__import__("math").isqrt(p),2)):
            continue
        u,v=0,1
        for _ in range(a.period): u,v=v,(u+v)%p
        if (u,v)==(0,1):primes.append(p)
    print(json.dumps(search(a.period,primes,a.parity,a.starts),indent=2))
