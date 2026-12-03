"""Supply small independent generic integer-dual gates at s=17 and 18."""
from collections import Counter
from bisect import bisect_left
from fractions import Fraction
from pathlib import Path
from itertools import combinations,combinations_with_replacement
import json
def systems(s):
    p=[2**i for i in range(s)]
    m={sum(v) for j in range(3) for v in combinations(p,j)}
    f={a-b for a in m for b in m if a>b}
    p.append(2**s)
    es=sorted({sum(v) for j in range(3) for v in combinations_with_replacement(p,j)})
    return f,es
def gate(s,w,fd,es,d=512):
    events=Counter()
    for e in es:
        events[-e]+=1;events[w-e]-=1
    ks=sorted(events);weights={};v=0
    for i,x in enumerate(ks[:-1]):
        v+=events[x]
        if v:
            for t in range(x//d,(ks[i+1]-1)//d+1):
                weights[t]=max(v,weights.get(t,0))
    reps=Counter(weights.values())
    cap=2*sum(1 for t in range(1,d) if t not in fd)
    # Exact integer prices as a minor reimplementation of the common dual.
    for price in range(1,110):
        ub=cap*price
        for v,mult in reps.items():
            k=(v+price-1)//price
            ub+=mult*(v*k-price*(k*(k-1)//2))
        if ub<w:return [s,w,d,0,price,1,ub]
if __name__=='__main__':
    rows=[]
    for s in [17,18]:
        f,es=systems(s)
        for w in range(15000,40001,500):
            r=next((row for d in [256,512,1024] if (row:=gate(s,w,f,es,d))),None)
            if r:break
        assert r
        rows.append(r)
    print(rows)
    (Path(__file__).parent/'span-seventeen-eighteen-duals.json').write_text(json.dumps(rows,indent=2)+'\n')
