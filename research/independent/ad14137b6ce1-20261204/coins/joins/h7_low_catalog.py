"""Stage-specific protected masks and exact one-high residual event histogram."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys
from probe_h7_low import room
from wide_bin_moments import volume


def to_bitmap(vals, size):
    b=bytearray(size//8 + 1)
    for v in vals:b[v//8]|=1<<(v%8)
    return int.from_bytes(b,'little')

@lru_cache(maxsize=2)
def masks(bits):
    power=list(range(bits));N=1<<bits
    vs=[0]; layers=[]
    for k in range(1,7):
        layer=[sum(1<<d for d in t) for t in combinations(power,k)]
        vs.extend(layer)
        layers.append((layer,to_bitmap(vs,N),to_bitmap((N-v for v in vs),N)))
    return layers

def banned(s,bits,reserve,debug=False):
    B=1<<s;L=1<<bits;clip=(1<<L)-1;ban=0
    costs=[[room(k,s-e) for e in range(bits)] for k in range(7)]
    limits=[[int((reserve-cost)*B) for cost in row] for row in costs]
    for k,(layer,pos,neg) in enumerate(masks(bits),1):
        count=0
        for v in layer:
            prefix=0;n=v;valid=True
            for q in range(1,k+1):
                e=n.bit_length()-1
                p=1<<e;prefix+=p;n-=p
                if (1<<q)*p>B or (q>=3 and prefix>=limits[q][e]):
                    valid=False;break
            if not valid:continue
            ban |= (pos>>v) | (neg>>(L-v))
            count+=1
        if debug:print(k,count,flush=True)
    return ban&clip

@lru_cache(maxsize=1)
def residuals(s):
    return sorted({sum(1<<d for d in ds)+(b<<s) for k in range(7) for ds in combinations(range(s),k) for b in range(7-k)})

@lru_cache(maxsize=3)
def events(s,W):
    c=Counter()
    for v in residuals(s):
        c[-v]+=1;c[W-v]-=1
    xs=sorted(c); ans=[];lev=0
    for i in range(len(xs)-1):
        lev+=c[xs[i]]
        if lev:ans.append((xs[i],xs[i+1]-1,lev))
    return ans

def weights(s,W,d,shift):
    b={};inside=Counter()
    for lo,hi,v in events(s,W):
        a=(lo+shift)//d;z=(hi+shift)//d
        b[a]=max(v,b.get(a,0))
        if z>a:b[z]=max(v,b.get(z,0))
        if z>a+1:inside[v]+=z-a-1
    inside.update(b.values())
    return inside

if __name__=='__main__':
    from finite_bins import dual_bound
    s,bits,k=map(int,sys.argv[1:4])
    reserve=F(k,1000);B=1<<s
    ban=banned(s,bits,reserve,debug=True);L=1<<bits
    miss=(~ban)&((1<<L)-1)&~1
    first=(miss&-miss).bit_length()-1 if miss else L
    print('first',first,flush=True)
    for w in [15,16,17,18]:
        W=1<<w
        for d in sorted({first, (1<<19),3*(1<<17),(1<<18),first//2}):
            if d<1 or d>L: continue
            bad=(miss&((1<<d)-1)).bit_count()
            if bad>300:continue
            for sh in [0,d//2]:
                hist=weights(s,W,d,sh)
                bound=dual_bound(hist,bad)
                if bound<W:print('PASS',s,bits,k,W,d,sh,bad,bound,flush=True);break
