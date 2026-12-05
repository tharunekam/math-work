"""Compare the inverse-pair coordinates against modular exponent inverses."""
from math import gcd
from random import Random
from pathlib import Path
import json
from assemble import normalized,inverse_pair
def run():
    totals={}
    for m in (3,5,7,23):
        q=2**m;a=q-1;h=q+1;M=q*q-1;count=0
        if m==23:
            rng=Random(20261205);values=[rng.randrange(1,M) for _ in range(20000)]
        else:values=range(1,M)
        for d in values:
            if gcd(d,M)!=1:continue
            v=normalized(m,d%a,d%h)
            orbit={((d<<j)%M) for j in range(2*m)}
            brute=min((u%a,u%h) for u in orbit)
            assert brute==v
            inv=pow(d,-1,M)
            inv_coords=inverse_pair(m,*v)
            assert inv_coords==min((u%a,u%h) for u in ((inv<<j)%M for j in range(2*m)))
            assert inverse_pair(m,*inv_coords)==v
            count+=1
        totals[2*m]=count
    return totals
if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
