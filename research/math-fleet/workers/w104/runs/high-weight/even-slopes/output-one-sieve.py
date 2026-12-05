"""Exact circle-residue sieve at output one for arbitrary unit slopes (small subfields)."""
import csv
import math
import runpy
import sys
from pathlib import Path
from functools import lru_cache
EvenField=runpy.run_path(str(Path(__file__).with_name("search-even.py")))["EvenField"]


def sieve(m):
    K=EvenField(m); q=K.q; mod=q+1
    factors=[];a=mod
    for p in range(2,math.isqrt(mod)+2):
        if a%p==0:
            factors.append(p)
            while a%p==0:a//=p
    if a>1:factors.append(a)
    for u in range(q):
        generator=K.extpow(u+q,q-1)
        if all(K.extpow(generator,mod//p)!=1 for p in factors):break
    assert generator!=1
    hs={}
    z=1
    # Relative trace of A+B omega is B.
    for i in range(1,mod//2+1):
        z=K.extmul(z,generator)
        h=z//q
        assert h and h not in hs
        hs[h]=i
    assert len(hs)==q//2
    roots={}
    for h,i in hs.items():
        j=hs.get(K.inv(h))
        if j is None:continue
        g=math.gcd(i,mod)
        if j%g:continue
        m0=mod//g
        u=(j//g)*pow(i//g,-1,m0)%m0
        for v in {u,(-u)%m0}:
            for r in range(v,mod,m0):
                if math.gcd(r,mod)==1:
                    roots.setdefault(r,i)
    # These residues guarantee at least 6 actual inputs, including the 4 base inputs.
    return K,generator,roots

if __name__=='__main__':
    writer=csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(["m","modulus","eta","generator","torus_slope","circle_power"])
    for m in map(int,sys.argv[1:]):
        K,g,roots=sieve(m)
        for r,i in sorted(roots.items()):
            writer.writerow([m,K.poly,K.eta,g,r,i])
        print(f"m={m}: {len(roots)} excluded unit residues of {sum(math.gcd(r,K.q+1)==1 for r in range(1,K.q+1))}",file=sys.stderr)
