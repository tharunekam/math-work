"""Independent reference filter for short-horizon event releases.

Input: disjoint unused tile labels, allowed (width,height) orientations, and
positive release demands at times in [row,row+minimum_unused_height).
Return False only when the disjoint-use relaxation has no matching.
This is NOT a coordinate solver or a Lean certificate.
"""
from itertools import product, combinations


def feasible_widths(orientations, remaining_height, target):
    return [tuple(sorted({w for w,h in choices if h <= remaining_height and w <= target}))
            for choices in orientations]


def width_bits(widths, target):
    result=1
    cap=(1<<(target+1))-1
    for choices in widths:
        old=result
        for w in choices:
            result |= old << w
        result &= cap
    return result


def demand_profile(orientations, remaining_height, target):
    widths=feasible_widths(orientations,remaining_height,target)
    n=len(widths)
    dp=[0]+[n+1]*target
    for choices in widths:
        old=dp[:]
        for w in choices:
            for s in range(w,target+1):
                dp[s]=min(dp[s],old[s-w]+1)
    if dp[target]>n:
        return None
    possible=[]
    for i,choices in enumerate(widths):
        bits=width_bits(widths[:i]+widths[i+1:],target)
        if any((bits>>(target-w))&1 for w in choices):
            possible.append(i)
    return dp[target],tuple(possible)


def early_hall(orientations, releases, side, row):
    if not orientations:
        return not releases
    h=min(h for choices in orientations for _,h in choices)
    if any(t<row or t>=row+h or d<=0 for t,d in releases):
        raise ValueError('releases must lie in the half-open no-new-finish horizon')
    if len({t for t,_ in releases}) != len(releases):
        raise ValueError('combine coincident releases first')
    clones=[]
    for t,d in releases:
        p=demand_profile(orientations,side-t,d)
        if p is None:
            return False
        k, eligible=p
        clones.extend([eligible]*k)
    owner={}
    def augment(j,seen):
        for i in clones[j]:
            if i in seen: continue
            seen.add(i)
            if i not in owner or augment(owner[i],seen):
                owner[i]=j
                return True
        return False
    return all(augment(j,set()) for j in range(len(clones)))


def exact_masks(orientations,remaining,target):
    """Independent brute-force oracle for a single event (small cases only)."""
    result=set()
    for plan in product(*[[(0,0),*choices] for choices in orientations]):
        if all(h<=remaining for _,h in plan) and sum(w for w,_ in plan)==target:
            result.add(sum((1<<i) for i,(w,_) in enumerate(plan) if w))
    return result


def exact_two_event(orientations,side,row,a,b):
    A=exact_masks(orientations,side-row,a)
    B=exact_masks(orientations,side-row-1,b)
    return any(not (x&y) for x in A for y in B)


def oblongs(labels):
    return [[(k,k+1),(k+1,k)] for k in labels]


if __name__=='__main__':
    # Strictness witness: both demands individually attainable; cumulative 20
    # attainable; old narrow-release cutoff (10<2*4) is false.
    O=oblongs([4,7,8,10,18]); releases=[(100,10),(101,10)]
    assert exact_masks(O,262,10)=={8}
    assert exact_masks(O,261,10)=={8}
    assert exact_masks(O,261,20)
    assert not early_hall(O,releases,362,100)
    print('strictness: two 10-wide releases, both need label 10; total 20 attainable; rejected')
    profiles=cases=exact_feasible=hall_rejected=extra_rejected=0
    # Small abstract-state regression; no W101 coordinate-search replay.
    for labels in combinations([3,4,5,7,8,10,12],4):
        O=oblongs(labels)
        for remaining in (max(labels),max(labels)+2):
            side=remaining+20; row=20; W=sum(k+1 for k in labels)
            masks=[{d:exact_masks(O,remaining-t,d) for d in range(1,W+1)} for t in (0,1)]
            for t in (0,1):
                for d,S in masks[t].items():
                    p=demand_profile(O,remaining-t,d)
                    want=None if not S else (min(x.bit_count() for x in S),tuple(i for i in range(len(labels)) if any(x>>i&1 for x in S)))
                    assert p==want,(labels,remaining,t,d,p,want)
                    profiles+=1
            for a,A in masks[0].items():
                if not A: continue
                for b,B in masks[1].items():
                    if not B: continue
                    exact=any(not (x&y) for x in A for y in B)
                    got=early_hall(O,[(row,a),(row+1,b)],side,row)
                    assert not exact or got,(labels,remaining,a,b)
                    cases+=1; exact_feasible+=exact; hall_rejected+=not got
                    if not got and a>=2*min(labels) and b>=2*min(labels) and a+b<=W and (width_bits(feasible_widths(O,side, W),W)>>(a+b))&1:
                        extra_rejected+=1
    print(f'profile_oracle_checks={profiles} two_event_cases={cases} exact_feasible={exact_feasible} hall_rejected={hall_rejected} extra_rejected={extra_rejected}')
