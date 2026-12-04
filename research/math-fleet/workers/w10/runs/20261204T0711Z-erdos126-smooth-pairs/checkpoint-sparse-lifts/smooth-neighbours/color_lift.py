"""Construct a compatible subset by orienting only the unwanted prime residue classes."""
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from collections import defaultdict,Counter
import json
from palette import pf
d=Path(__file__).resolve().parent
def assign(X,y,T):
    pairs=list(combinations(X,2));primes=sorted(set().union(*(pf(a+b)for a,b in pairs))-{p for p in range(y+1)}-set(T)) if pairs else []
    constraints=[]
    for p in primes:
        groups=defaultdict(set)
        for x in X:groups[x%p].add(x)
        if len(groups[0])>1:constraints.append([frozenset([x])for x in sorted(groups[0])])
        for r in list(groups):
            if r and 2*r<p and groups.get(p-r):constraints.append([groups[r],groups[p-r]])
    denom={x:1 for x in X}
    for opts in constraints:
        for part in opts:
            for x in part:denom[x]*=len(opts)
    expect=sum((Fraction(1,denom[x])for x in X),Fraction())
    live=set(X)
    for options in constraints:
        scope=set().union(*options)
        for x in live&scope:denom[x]//=len(options)
        best=max(options,key=lambda o:sum((Fraction(1,denom[x])for x in live&o),Fraction()))
        live-=scope-set(best)
    assert len(live)>=expect
    for a,b in combinations(live,2):assert all(p<=y or p in T for p in pf(a+b))
    return expect,sorted(live)
out=[]
for y in [19,29,37]:
    best=defaultdict(lambda:{'expect':Fraction(0),'realized':0})
    for line in(d/f'neighbors-{y}.tsv').read_text().splitlines():
        idx,*X=map(int,line.split())
        counts=Counter(p for x,z in combinations(X,2)for p in pf(x+z)if p>y)
        for num in [0,1,2]:
            T=[p for p,c in counts.most_common(num)]
            E,L=assign(X,y,T);k=best[num]
            if (E,len(L))>(k['expect'],k['realized']):
                best[num]=dict(expect=E,realized=len(L),index=idx,selected=L,palette=T,available=len(X))
    out.append(dict(y=y,best={k:{**v,'expect':str(v['expect'])}for k,v in best.items()}))
(d/'color-lift.json').write_text(json.dumps(out,indent=2)+'\n')
for r in out:print(r['y'],[(k,b['expect'],b['realized'])for k,b in r['best'].items()])
