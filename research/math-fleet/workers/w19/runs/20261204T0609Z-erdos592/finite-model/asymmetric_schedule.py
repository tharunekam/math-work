"""Asymmetric extension of height_schedule; no strategy claim is made."""
from functools import lru_cache
from height_schedule import PAIRS, ROLES


def solve_profiles(profiles, height, certificate=True):
    profiles = tuple((tuple(x), tuple(y)) for x,y in profiles)
    totals = tuple((len(x)+1, len(y)+1) for x,y in profiles)
    assert all(a == b+1 for a,b in totals)
    ends = tuple(a+b for a,b in totals)

    def count(s, side):
        return (s+1)//2 if side == 0 else s//2

    def turn(pair, clocks):
        a,b = PAIRS[pair]
        if clocks[pair] < ends[pair]:
            return a if clocks[pair]%2 == 0 else b
        c_finished = clocks[1] == ends[1] and clocks[2] == ends[2]
        return a if b == 2 and c_finished else b

    @lru_cache(None)
    def search(clocks,pending):
        if clocks == ends:
            return ()
        for owner, roles in enumerate(ROLES):
            if not all(turn(pair,clocks) == owner for pair,_ in roles):
                continue
            ns = [count(clocks[p],side) for p,side in roles]
            cap = min([profiles[p][side][n-1] for n,(p,side) in zip(ns,roles)
                       if 0<n<totals[p][side]] or [height])
            gap = cap if any(ns) else 0
            for mask in (3,1,2):
                after=list(clocks)
                acc=list(pending)
                good=True
                for j,(p,side) in enumerate(roles):
                    n=ns[j]
                    loc=2*owner+j
                    if 0<n<totals[p][side]:
                        acc[loc]=max(acc[loc],gap)
                    if mask&(1<<j):
                        if clocks[p] == ends[p] or clocks[p]%2 != side or (
                            n and acc[loc] != profiles[p][side][n-1]):
                            good=False
                            break
                        after[p]+=1
                        acc[loc]=0
                if good:
                    tail=search(tuple(after),tuple(acc))
                    if tail is not None:
                        return ((owner,mask,gap),)+tail if certificate else ()
        return None
    result=search((0,0,0),(0,0,0,0,0,0))
    return result,search.cache_info()._asdict()


if __name__ == '__main__':
    import json
    hx=(1,2,3,2,1)
    profiles=((hx,(1,2,1,1)),(hx,(3,3,3,3)),(hx,(1,1,1,1)))
    result,stats=solve_profiles(profiles,3)
    print(json.dumps({'profiles':profiles,'schedule':result,'stats':stats}))
