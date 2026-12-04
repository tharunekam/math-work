"""Simultaneous projections of an ordered union of three disjoint, level-labeled sets.

Runs are nonempty. Every interior run has the prescribed level at its LAST
point. A first or last run of either owner is allowed any last-point level:
this relaxes the convention that sets containing extreme points have top level.
Distinct from the clock/marked-leaf game model. No ordinal unavoidability claim.
"""
from collections import deque
from functools import lru_cache
import json

FOUR = (4,4,1,1,1,1,3,2,1,2,4,2,1,2,3,1,1,1,1,4,4)
THREE = (3,3,1,3,2,3,1,3,3)
PAIRS = ((0,1),(0,2),(1,2))

def analyze(pattern, *, maxima=False, emit_rows=None):
    L, K = len(pattern), max(pattern)
    assert L >= 5 and L % 2 == 1
    # 0: unseen. Otherwise 1+2*run+bit, where bit means the current
    # run is allowed to finish at its current last point.
    @lru_cache(None)
    def step(pair, code, owner, height):
        a,b = PAIRS[pair]
        if owner not in (a,b):
            return code
        side = int(owner == b)
        if code == 0:
            if side: return None
            run, continuing, good = 0, False, False
        else:
            run, good = divmod(code-1,2)
            continuing = side == run % 2
            if not continuing:
                if not good or run+1 == L: return None
                run += 1
        if maxima:
            if height > pattern[run]: return None
            good = (continuing and good) or pattern[run] == height
        else:
            good = run in (0,1,L-2,L-1) or pattern[run] == height
        return 1 + 2*run + int(good)

    origin=(0,0,0)
    goal=(2*L,)*3
    seen={origin:None}
    queue=deque([origin])
    transitions=0
    while queue:
        s=queue.popleft()
        for owner in range(3):
            for h in range(1,K+1):
                t=tuple(step(i,c,owner,h) for i,c in enumerate(s))
                if None in t: continue
                transitions+=1
                if t not in seen:
                    seen[t]=(s,owner,h)
                    queue.append(t)
    if emit_rows is not None:
        ordered=list(seen)
        addresses={s:i for i,s in enumerate(ordered)}
        base=2*L+1
        for s in ordered:
            edges=[]
            for o in range(3):
                for h in range(1,K+1):
                    t=tuple(step(i,c,o,h) for i,c in enumerate(s))
                    edges.append(addresses.get(t,0))
            emit_rows.append(((s[0]*base+s[1])*base+s[2],edges))
    word=None
    if goal in seen:
        word=[]
        t=goal
        while t != origin:
            t, owner, h = seen[t]
            word.append([owner,h])
        word.reverse()
        # Check actual projections directly, without using state transitions.
        for a,b in PAIRS:
            runs=[]
            for owner,h in word:
                if owner not in (a,b): continue
                if not runs or runs[-1][0] != owner: runs.append([owner,h])
                else: runs[-1][1]=max(h,runs[-1][1]) if maxima else h
            assert len(runs)==L and all(r[0] == (a,b)[j%2] for j,r in enumerate(runs))
            assert all(runs[j][1] == pattern[j] for j in (range(L) if maxima else range(2,L-2)))
    return dict(metric='run maximum' if maxima else 'interior last-point',pattern=pattern,states=len(seen),labeled_transitions=transitions,
                triangle=goal in seen,witness=word)

if __name__=='__main__':
    print(json.dumps({"model":"last-point level of interior runs, unrestricted extreme runs",
                      "height_four":analyze(FOUR),"height_three":analyze(THREE),
                      "four_max":analyze(FOUR,maxima=True),"three_max":analyze(THREE,maxima=True)},indent=2))
