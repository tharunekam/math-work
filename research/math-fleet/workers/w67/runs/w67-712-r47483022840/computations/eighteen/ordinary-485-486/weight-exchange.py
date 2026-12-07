"""Close the known arbitrary-weight certificate under single-arc exchanges."""
from collections import Counter,defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import chain
from math import gcd,lcm
from pathlib import Path
import json
P=Path(__file__).resolve().parent
def vector(a,b,c,d):
    v=[0]*18;v[a]-=2;v[b]-=1;v[c]+=2;v[d]+=1
    return tuple(v)
def opposite(v):return tuple(-x for x in v)

@lru_cache(None)
def positive_dependence(inputs):
    pool=list(inputs);ids=list(range(len(pool)))
    while pool:
        coords=list(zip(*pool))
        # A nonnegative dependence cannot use a nonzero entry in a one-sided row.
        one=[j for j,row in enumerate(coords) if min(row)==0<max(row) or min(row)<max(row)==0 or min(row)>0 or max(row)<0]
        if not one:break
        keep=[i for i,v in enumerate(pool) if not any(v[j] for j in one)]
        ids=[ids[i] for i in keep];pool=[pool[i] for i in keep]
    if not pool:return None
    distinct={v:i for i,v in enumerate(pool)}
    for i,v in enumerate(pool):
        j=distinct.get(opposite(v))
        if j is not None:return [(ids[i],1),(ids[j],1)]
    import numpy as np
    from scipy.optimize import linprog
    a=np.array(pool,dtype=float).T;rhs=np.zeros(19);rhs[-1]=1
    fit=linprog(np.zeros(len(pool)),A_eq=np.vstack([a,np.ones(len(pool))]),b_eq=rhs,bounds=(0,None),method='highs')
    if fit.status==2:return None
    if fit.status!=0:raise ValueError(fit.message)
    rows=[(ids[i],Fraction(float(y)).limit_denominator(1000000)) for i,y in enumerate(fit.x) if y>1e-9]
    den=lcm(*(y.denominator for _,y in rows));ints=[(i,int(x*den)) for i,x in rows]
    if not ints or not all(w>0 for _,w in ints) or any(sum(w*inputs[i][j] for i,w in ints) for j in range(18)):
        raise ValueError('inexact solver witness')
    return ints

def main():
    groups={};known=set()
    for line in (P/'485-good.tsv').read_text().splitlines():
        i,g,s=map(int,line.split());groups[i]=g
        if s:known.add(i)
    assert len(groups)==32891 and len(known)==14464
    adj=defaultdict(list)
    for line in (P/'485-moves.tsv').read_text().splitlines():
        i,j,a,b,c,d=map(int,line.split());assert groups[i]==groups[j]
        v=vector(a,b,c,d);adj[i].append((j,v));adj[j].append((i,opposite(v)))
    active=set(groups);stats=[]
    while True:
        lost=[];proofs={}
        for i in sorted(active-known):
            opts={v:j for j,v in adj[i] if j in active}
            keys=tuple(sorted(opts))
            weights=positive_dependence(keys)
            if weights is None:lost.append(i)
            else:proofs[i]=[(opts[keys[k]],w) for k,w in weights]
        stats.append(len(lost))
        if not lost:break
        active.difference_update(lost)
    counts=Counter(groups[i] for i in active);allcounts=Counter(groups.values())
    summary={'direct':len(known),'total_certified':len(active),'additional':len(active-known),'removals_by_round':stats,
             'all_assignments_covered_models':sum(counts[k]==n for k,n in allcounts.items()),'some_assignment_covered_models':len(counts)}
    (P/'485-exchange-proofs.json').write_text(json.dumps(proofs,separators=(',',':'))+'\n')
    print(json.dumps(summary))
if __name__=='__main__':main()
