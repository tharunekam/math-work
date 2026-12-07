#!/usr/bin/env python3
"""Replay the 17 stationary rows and 22 moving rows for vertical step 2160."""
from math import gcd,isqrt
from pathlib import Path
import json

def main():
    C=json.loads(Path(__file__).with_name("stripe-2160.json").read_text())
    old,R=C["old"],C["repair"]
    assert (len(old),len(R))==(17,22)
    m,M=int(C["m"]),int(C["modulus"])
    residues=[]
    for p,n,c in old:
        assert 5040%n==0 and pow(2,n,p)==1 and pow(3,2160,p)==1
        residues.append((p,-pow(pow(2,c,p),-1,p)%p))
    for p,e,a,b,c,g in R:
        assert pow(g,e,p)==1 and pow(g,a,p)==2 and pow(g,b,p)==3
        assert a*11340%e==0 and b*136080%e==0
        residues.append((p,-pow(pow(g,c,p),-1,p)%p))
    x,n=1,6
    for p,c in residues:
        assert p>3 and all(p%d for d in range(2,isqrt(p)+1)) and gcd(n,p)==1
        x+=n*((c-x)*pow(n,-1,p)%p);n*=p
    assert (x,n)==(m,M) and m>max(p for p,c in residues)
    missed=[k for k in range(5040) if all(k%n!=c%n for p,n,c in old)]
    assert missed==[k for k in range(5040) if k%180 in [96,156]] and len(missed)==56
    multiplicities={};essential=set()
    for k0 in (96,156):
        for u in range(63):
            for v in range(63):
                k,l=k0+180*u,2160*v
                hits=[p for p,e,a,b,c,g in R if (a*k+b*l-c)%e==0]
                assert hits and all((m%p*pow(2,k,p)*pow(3,l,p)+1)%p==0 for p in hits)
                multiplicities[len(hits)]=multiplicities.get(len(hits),0)+1
                if len(hits)==1: essential.add(hits[0])
    assert len(essential)==22 and sum(multiplicities.values())==7938
    print(json.dumps(dict(vertical_step=2160,old_horizontal_period=5040,old_holes=56,
        exceptional_residues=[96,156],exception_period=180,fine_children=7938,
        remaining_holes=0,ordinary_primes=39,fine_hit_multiplicities=multiplicities,
        m=str(m),modulus=str(M)),sort_keys=True))
if __name__=="__main__":main()
