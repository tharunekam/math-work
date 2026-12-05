"""Remove redundant congruences while preserving a certified first-moment upper target."""
import argparse,json
from fractions import Fraction
from math import gcd,prod
from pathlib import Path
import numpy as np
from search import orbit
from verify import log_phi_interval

def main(record,target):
    T=record["period"]
    ps=record["primes"]
    residues=record["residues"]
    fib=orbit(2,T)
    si,ti=np.nonzero(((fib[:,None]+fib[None,:])%2!=residues[0]) &
                     ((fib[:,None]!=0)|(fib[None,:]!=0)))
    matches={}
    for p,r in zip(ps[1:],residues[1:]):
        f=orbit(p,T)
        square=np.array([pow(int(x),2,p) for x in f],dtype=np.int64)
        matches[p]=(f[si]+square[ti])%p==r
    live=set(matches)
    hits=sum(m.astype(np.int16) for m in matches.values())
    raw=len(hits)
    lo,_=log_phi_interval()
    def rat(chosen,C):
        return Fraction(C*prod(chosen), T*T*prod(p-1 for p in chosen))
    while live:
        C=int((hits==0).sum())
        options=[]
        for p in live:
            after=C+int(np.count_nonzero((hits==1)&matches[p]))
            coeff=rat(live-{p},after)/lo**2
            if coeff<target:options.append((p,after))
        if not options:break
        p,_=max(options)
        live.remove(p)
        hits-=matches[p]
    subset=[p for p in ps if p==2 or p in live]
    C=int((hits==0).sum())
    M=prod(subset)
    r=record['residue']%M
    k=rat(live,C)
    assert k/lo**2<target and raw>0
    return dict(period=T,primes=subset,modulus=M,parity=r%2,residue=r,residues=[r%p for p in subset],
                C=C,rational_factor=[k.numerator,k.denominator])

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("record",type=Path);a.add_argument("--target",default="1")
    op=a.parse_args()
    print(json.dumps(main(json.loads(op.record.read_text()),Fraction(op.target)),indent=2))
