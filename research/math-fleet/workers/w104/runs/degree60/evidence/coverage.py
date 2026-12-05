"""Independent coverage via CRT on actual ambient exponents at all three subdegrees."""
import csv
import gzip
import math
import sys
from functools import lru_cache
from pathlib import Path

root=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
q=2**30; A=q-1; H=q+1; M=q*q-1

def orbit(d,n):return {(d<<j)%(2**n-1) for j in range(n)}

def local(n):
    order=2**n-1; base=n//2
    representatives={order-1}
    if n==30:
        for j in range(1,base):
            if math.gcd(j,n)==2:
                representatives.update((2**j+1,2**(2*j)-2**j+1))
    else:
        assert n in (12,20,60) and base%4==2
        representatives.add(2**base+2**(base//2)+1)
    representatives.update([pow(d,-1,order) for d in representatives])
    return {min(orbit(d,n)) for d in representatives}

def join(a,mod_a,b,mod_b):
    g=math.gcd(mod_a,mod_b)
    if (a-b)%g:return None
    t=(b-a)//g*pow(mod_a//g,-1,mod_b//g)%(mod_b//g)
    return a+t*mod_a,math.lcm(mod_a,mod_b)

@lru_cache(None)
def base_shift(s):return min(((s<<j)%A,j) for j in range(30))

def key(s,r):
    canonical,j=base_shift(s);rho=(r<<j)%H
    return (canonical<<30)|min(rho,H-rho)

def all_allowed():
    low={n:set.union(*(orbit(d,n) for d in local(n))) for n in (12,20)}
    seen=set()
    for s in local(30):
        projections=set()
        for x in low[12]:
            sub=join(s,A,x,2**12-1)
            if sub is None:continue
            for y in low[20]:
                joined=join(*sub,y,2**20-1)
                if joined is not None:projections.add(joined)
        for a,mod in projections:
            for d in range(a,M,mod):
                if math.gcd(d,M)==1:seen.add(key(s,d%H))
    return seen

def covered(files):
    negative=set(); claimed=set()
    for filename in files:
        path=root/filename
        source=path.open() if path.exists() else gzip.open(str(path)+'.gz','rt')
        for row in csv.DictReader(source):
            s,r,d=int(row['s']),int(row['r']),int(row['d'])
            assert d%A==s and d%H==r
            k=key(s,r); ki=key(pow(s,-1,A),pow(r,-1,H))
            if row['status']=='6':negative.update((k,ki))
            else:assert row['status']=='open'
            claimed.add(k)
    return negative,claimed

if __name__=='__main__':
    expected=all_allowed()
    assert len(expected)==396000
    negative,claimed=covered(['gold4.csv','gold14.csv','inverse0.csv','inverse1.csv'])
    assert len(claimed)==198002
    positives={key(d%A,d%H) for d in local(60)}
    remaining=sorted(expected-negative-positives)
    print(f'projected_orbits={len(expected)} direct_search_classes={len(claimed)} certified_negative={len(negative)} standard_positives={len(positives)} unexplained={len(remaining)}')
    for k in remaining[:40]:print('unexplained base, torus:',k>>30,k%(1<<30))
    assert len(positives)==3 and not (negative&positives) and negative|positives==expected
