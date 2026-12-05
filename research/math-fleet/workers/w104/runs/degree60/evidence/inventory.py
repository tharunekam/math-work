"""Every 60-dimensional orbit consistent with the exact 12,20,30 projections."""
import sys
from pathlib import Path
from math import gcd
from project import standard,orbit,crt

p=Path(__file__).resolve().parent
q=1<<30; A=q-1; H=q+1; M=q*q-1
local={n:set.union(*(orbit(d,n) for d in standard(n))) for n in (12,20)}
bases=standard(30)

def allowed(s):
    rs={n:{d%(2**(n//2)+1) for d in good if (d-s)%(2**(n//2)-1)==0} for n,good in local.items()}
    return sorted({r for u in rs[12] for v in rs[20] if (r:=crt(u,65,v,1025)) is not None})

def canon(s,r):
    basis=min(orbit(s,30));k=next(i for i in range(30) if s*2**i%A==basis)
    v=(r<<k)%H
    return basis,min(v,H-v)

def slopes(s):
    for c in allowed(s):
        for r in range(c,H//2+1,13325):
            if gcd(r,H)==1:yield r

if __name__=='__main__':
    ss=[s for s in bases if allowed(s)];assert len(ss)==5
    representative=[17,16385,A-1]
    representatives={min(orbit(s,30)) for s in representative}
    inverses={min(orbit(pow(s,-1,A),30)) for s in representative}
    assert set(ss)==representatives|inverses and len(representatives&inverses)==1
    destination=Path(sys.argv[1]) if len(sys.argv)>1 else p/'shards.tsv'
    with destination.open('w') as f:
        for s in representative:
            for r in sorted(slopes(s)):
                ri=pow(r,-1,H);ri=min(ri,H-ri)
                if s==A-1 and r>ri:continue
                d=s+A*((r-s)*pow(A,-1,H)%H)
                print(s,r,d,file=f)
    for s in ss:print(s,allowed(s),sum(1 for r in slopes(s)))
