"""Exact incidence and pulling-simplex exploration of the nine-vertex polytope."""
from functools import cache
from itertools import combinations
from collections import Counter
from interpolate import *
import json
from pathlib import Path
FACETS=[frozenset(i for i,v in enumerate(V) if g@v==0) for g in C]
@cache
def faces(face):
    fs={face&f for f in FACETS if face&f and face&f<face}
    return tuple(sorted((f for f in fs if not any(f<g for g in fs)),key=lambda x:(len(x),sorted(x))))
@cache
def pull(face):
    if len(face)==1:return (tuple(face),)
    # Anchor with most incident facets, breaking ties by lower global index.
    a=max(face,key=lambda i:(sum(i in f for f in faces(face)),-i))
    out=set()
    for f in faces(face):
        if a not in f:
            out.update(tuple(sorted((a,*s))) for s in pull(f))
    return tuple(sorted(out))
if __name__=='__main__':
    allv=frozenset(range(len(V)))
    ss=pull(allv);print('simplices',len(ss),Counter(map(len,ss)),flush=True)
    pairs0=[(i,j) for i,j in combinations(range(len(V)),2) if not any(compat[i,j])]
    print('incompatible pairs',len(pairs0),'in simplices',sum(any(i in s and j in s for i,j in pairs0) for s in ss),flush=True)
    vs=set();fail=[];solved={}
    for k,s in enumerate(ss):
        if any(i in s and j in s for i,j in pairs0):fail.append(s);continue
        ans,st=search(s,3000)
        if ans is None:fail.append(s)
        else:solved[s]=ans
    print('simplex solved',len(solved),'unsolved',len(fail),flush=True)
    json.dump({'simplices':ss,'unsolved':fail,'incompatible_pairs':pairs0,
      'succeeded':[{'v':list(k),'halves':[v[i] for i in k]} for k,v in solved.items()]},
        open(Path(__file__).with_name('triangle-discovery.json'),'w'))
