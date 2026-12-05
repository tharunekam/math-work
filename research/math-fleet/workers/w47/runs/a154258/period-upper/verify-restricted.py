"""Check a weighted prime-period deletion on every base cell used by the remaining core."""
from collections import defaultdict
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import json, sys

def read(p):
    return json.loads(Path(p).read_text())

full, cert, restricted = map(read,sys.argv[1:])
q, B, parity=cert["prime"],cert["B"],cert["parity"]
assert q>1 and all(q%i for i in range(2,int(q**0.5)+1))
assert parity==full["parity"]==restricted["parity"] and B%3==0
deleted={int(p):t for p,t in cert["deleted"]}
original={int(p):t for p,t in full["core"]}
assert deleted=={p:t for p,t in original.items() if t%q==0}
rest={p:t for p,t in original.items() if t%q}
assert list(rest)==list(map(int,restricted["core"]))
stride=lcm(6,*rest.values())
assert gcd(stride,q)==1 and stride%B==0
cells={}; weights=set()
for a,b,W,cap,total in cert["cells"]:
    assert 0<=a<B and 0<=b<B and (a,b) not in cells and W and len(W)==4 and min(W)>=0
    assert (a%3 or b%3) and (int(a%3!=0)+int(b%3!=0))%2!=parity
    assert total==W[0]*(q-1)**2+(W[1]+W[2])*(q-1)+W[3] and cap<total
    cells[a,b]=(tuple(W),cap,total)
    weights.add(tuple(W))
selection=restricted["restricted_pairs"]
assert selection["period"]==B and set(cells)==set(map(tuple,selection["cells"]))
sums={key:0 for key in cells}
for prime,t in deleted.items():
    g=gcd(t,stride);h=gcd(g,B)
    assert t//g==q
    x,y=0,1; fib=[]
    for _ in range(t):
        fib.append(x)
        x,y=y,(x+y)%prime
    assert (x,y)==(0,1)
    # The count vectors are exact histograms of the four kinds of lifted pairs.
    profiles=defaultdict(set)
    for a in range(g):
        for b in range(g):
            # A zero profile for a base excluded by original parity adds no mass.
            if g%3==0 and (not (a%3 or b%3) or (int(a%3!=0)+int(b%3!=0))%2==parity):continue
            hist={}
            for i in range(a,t,g):
                for j in range(b,t,g):
                    z=(fib[i]+fib[j]**2)%prime
                    if z not in hist: hist[z]=[0,0,0,0]
                    hist[z][int(i%q==0)+2*int(j%q==0)]+=1
            profiles[a%h,b%h].update(tuple(z) for z in hist.values())
    cache={}
    for (i,j),(W,_,_) in cells.items():
        key=(i%h,j%h,W)
        if key not in cache:
            cache[key]=max(sum(a*b for a,b in zip(W,C)) for C in profiles[i%h,j%h])
        sums[i,j]+=cache[key]
assert all(sums[p]==record[1]<record[2] for p,record in cells.items())
print(json.dumps({"parity":parity,"period":B,"checked_base_cells":len(cells),"eliminated_primes":len(deleted),
 "retained_primes":len(rest),"largest_weighted_fraction":str(max(Fraction(r[1],r[2]) for r in cells.values())),
 "mask_agrees_with_sample":True}))
