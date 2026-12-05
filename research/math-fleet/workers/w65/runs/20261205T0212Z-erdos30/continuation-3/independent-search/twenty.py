"""All endpoint-augmented 19-field rulers in 400 sites with four 100-site quarters."""
from math import gcd
from functools import lru_cache
from pathlib import Path
from collections import Counter
import json
from search import bose,optimize,sidon
from fourteen import masks

@lru_cache(None)
def scores(q,pattern):
    V=q*q-1
    counts=Counter(x%V for x in pattern)
    layers=[sum(1<<k for k,c in counts.items() if c>=h) for h in range(1,max(counts.values(),default=0)+1)]
    return tuple(max(sum((s&y).bit_count() for y in layers) for s in group) for group in masks(q))

def run():
    p=19;D=bose(p);V=p*p-1;m=10;W=100
    srcs={}
    for u in range(1,V):
        if gcd(u,V)>1:continue
        for a in D:
            base=tuple(sorted(u*(x-a)%V for x in D))+(V,)
            srcs.setdefault(base,(u,a))
    results=[]
    for q in (5,7,11):
        hist=Counter();best=None;best_key=(-1,-1);mx=0; tested=0
        for S,(u,a) in srcs.items():
            assert sidon(S)
            shifts=sorted({0,40}|{100*j-x for x in S for j in (1,2,3) if 0<100*j-x<40})
            for start,stop in zip(shifts,shifts[1:]):
                A=[x+start for x in S]
                bins=[[x for x in A if j*W<=x<(j+1)*W] for j in range(4)]
                vals=[scores(q,tuple(x-bin[0] for x in bin)) for bin in bins]
                count=sum(max(z) for z in vals)
                common=max(map(sum,zip(*vals)))
                hist[count,common]+=stop-start;tested+=1;mx=max(mx,common)
                if (count,count-common)>best_key:
                    best_key=(count,count-common)
                    best=(u,a,start,A)
        u,a,start,A=best
        out=optimize(m,q,A)
        assert (out['independent'],out['gain'])==best_key
        results.append(dict(chart_field=q,distinct_parents=len(srcs),translations_per_parent=40,
                            distinct_quarter_assignments=tested,max_common_over_domain=mx,
                            max_independent_over_domain=best_key[0],
                            histogram={f'{k[0]},{k[1]}':v for k,v in sorted(hist.items())},
                            best=dict(parent_unit=u,anchor=a,offset=start,source=A,**out)))
    return results
if __name__=='__main__':print(json.dumps(run(),indent=2))
