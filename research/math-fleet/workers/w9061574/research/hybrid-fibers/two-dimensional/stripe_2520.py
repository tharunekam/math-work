#!/usr/bin/env python3
"""Verify the two-section horizontal cover and its complete 15-fold repair."""
from math import gcd,isqrt,prod
from pathlib import Path
import json

def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))

def crt(rows):
    x,n=1,6
    for p,c in rows:
        assert gcd(n,p)==1
        x+=n*((c-x)*pow(n,-1,p)%p)
        n*=p
    return x,n

def main():
    data=json.loads(Path(__file__).with_name("stripe-2520.json").read_text())
    base,step,lift,T=(data[k] for k in ("horizontalBase","verticalStep","lift","period"))
    assert (base,step,lift,T)==(5040,2520,15,75600)
    assert T==base*lift
    old,repair=data["initialRows"],data["repairRows"]
    allp=[row[0] for row in old+repair]
    assert len(old)==31 and len(repair)==26 and len(set(allp))==57 and all(map(prime,allp))
    phases=[]
    for p,r in old:
        assert pow(2,base,p)==pow(3,base,p)==1
        phases.append((p,-pow(pow(2,r,p),-1,p)%p))
    for p,e,a,b,c,g in repair:
        assert T%e==0 and pow(g,e,p)==1 and pow(g,a,p)==2 and pow(g,b,p)==3
        phases.append((p,-pow(pow(g,c,p),-1,p)%p))
    m,M=crt(phases)
    assert (m,M)==(int(data["m"]),int(data["modulus"]))
    assert gcd(m,6)==1 and m>=max(allp) and M==6*prod(allp)
    holes=[]
    for k in range(base):
        for l in (0,step):
            if all((m%p*pow(2,k,p)*pow(3,l,p)+1)%p for p,r in old):
                holes.append([k,l])
    assert len(holes)==20 and holes==data["initialHoles"]
    multiplicity={}
    needed=set()
    for k0,l0 in holes:
        for u in range(lift):
            for v in range(lift):
                k,l=k0+base*u,l0+base*v
                hits=[]
                for p,e,a,b,c,g in repair:
                    hit=(a*k+b*l-c)%e==0
                    if hit:
                        assert (m%p*pow(2,k,p)*pow(3,l,p)+1)%p==0
                        hits.append(p)
                assert hits
                multiplicity[len(hits)]=multiplicity.get(len(hits),0)+1
                if len(hits)==1: needed.add(hits[0])
    assert len(needed)==len(repair) and sum(multiplicity.values())==4500
    print(json.dumps({"initial_cells":2*base,"initial_holes":len(holes),
        "fine_children":4500,"remaining_holes":0,"vertical_step":step,
        "period":T,"ordinary_primes":len(allp),"repair_primes":len(repair),
        "fine_hit_multiplicities":multiplicity,"m":str(m),"M":str(M)},sort_keys=True))
if __name__=="__main__": main()
