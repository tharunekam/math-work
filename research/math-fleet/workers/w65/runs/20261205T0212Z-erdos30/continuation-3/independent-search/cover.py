"""Exact best four-chart cover of each recorded 14-mark ruler with freely placed windows."""
from functools import lru_cache
from itertools import combinations
import json
from fourteen import starting_rulers,masks
from search import charts,sidon

def chart_masks(xs,q):
    n=len(xs);V=q*q-1
    # A window can begin at its first retained mark. Translating a window
    # this way preserves coverage of its old marks that lie in xs.
    windows=[sum(1<<i for i,x in enumerate(xs) if a<=x<a+36) for a in xs]
    out=[]
    for (u,D),root in zip(charts(q),masks(q)):
        supports={}
        for j,line in enumerate(root):
            pointmask=sum(1<<i for i,x in enumerate(xs) if line>>(x%V)&1)
            for k,window in enumerate(windows):
                s=pointmask&window
                if s:supports.setdefault(s,(u,(-1 if j>=V else 1),j%V,xs[k]))
        keys=sorted(supports,key=int.bit_count,reverse=True)
        maximal=[]
        for k in keys:
            if not any(k&other==k for other in maximal):maximal.append(k)
        out.append({s:supports[s] for s in maximal})
    return out


def best_cover(groups):
    bymask={}
    for d in groups:bymask.update(d)
    singles=sorted(bymask,key=int.bit_count,reverse=True)
    pairs={}
    for i,a in enumerate(singles):
        for b in singles[:i+1]:
            pairs.setdefault(a|b,(a,b))
    opts=sorted(pairs,key=int.bit_count,reverse=True)
    best=-1;winner=None
    for x in opts:
        if x.bit_count()+opts[0].bit_count()<=best:break
        for y in opts:
            if x.bit_count()+y.bit_count()<=best:break
            k=(x|y).bit_count()
            if k>best:
                best=k;winner=pairs[x]+pairs[y]
                if k==14:return k,[(s,bymask[s]) for s in winner]
    return best,[(s,bymask[s]) for s in winner]

def run():
    sources=list(dict.fromkeys(starting_rulers()))
    hist={}
    for q in [5,7,11,13,17,19,23]:
        for idx,xs in enumerate(sources):
            groups=chart_masks(xs,q)
            k,ch=best_cover(groups)
            hist[f'{q}:{k}']=hist.get(f'{q}:{k}',0)+1
            if k!=14:continue
            com=max([best_cover([g]) for g in groups],key=lambda z:z[0])[0]
            if com==14:continue
            return dict(tested=hist,source_index=idx,q=q,common=com,independent=k,source=xs,charts=[
                dict(unit=u,sign=sgn,phase=t,window=w,marks=[x for i,x in enumerate(xs) if mask>>i&1])
                for mask,(u,sgn,t,w) in ch])
    return dict(tested=hist,independent_14_with_strict_gain=False)

if __name__=='__main__':print(json.dumps(run(),indent=2))
