"""Exact autocorrelation counts; digit theorem certifies actual norm counts."""
import itertools as it, math, json
from pathlib import Path
from collections import Counter

def profiles(k):
    return [c for c in it.product((-1,0,1),repeat=k) if sum(c)==-1]

def palette(ee,pp):
    gap=sorted({v-u for i,u in enumerate(ee) for v in ee[i+1:]})
    indices={g:[(i,j) for i,u in enumerate(ee) for j,v in enumerate(ee) if j>i and v-u==g] for g in gap}
    return len({tuple([sum(v*v for v in c)]+[sum(c[i]*c[j] for i,j in indices[g]) for g in gap]) for c in pp})

out=[]
for k,L in [(3,12),(5,12),(7,11),(9,11)]:
    pp=profiles(k);baseline=palette(tuple(range(k)),pp);best=baseline;winners=[];hist=Counter();n=0
    for interior in it.combinations(range(1,L+1),k-1):
        ee=(0,)+interior
        if math.gcd(*ee)!=1:continue
        if tuple(ee[-1]-e for e in ee[::-1])<ee:continue
        K=palette(ee,pp);hist[K]+=1;n+=1
        if K<best:best=K;winners=[]
        if K==best:winners.append(ee)
    o=dict(k=k,L=L,profiles=len(pp),tested=n,baseline=baseline,best=best,winners=winners,histogram=dict(sorted(hist.items())))
    out.append(o);print(o,flush=True)
Path(__file__).with_name('exponent-search.json').write_text(json.dumps(out,indent=2)+'\n')
