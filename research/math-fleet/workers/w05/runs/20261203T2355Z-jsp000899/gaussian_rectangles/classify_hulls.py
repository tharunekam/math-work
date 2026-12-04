"""Classify projective 4-point circle sets with at most three chord types.

The ordered gaps are x,y,z,1-x-y-z. All arithmetic is rational.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from collections import Counter
from math import gcd, lcm
import json


ONE = (0, 0, 0, 1)
GAPS = ((1,0,0,0), (0,1,0,0), (0,0,1,0), (-1,-1,-1,1))
CHORDS = GAPS + ((1,1,0,0), (0,1,1,0))


def primitive(v):
    d = lcm(*(F(x).denominator for x in v))
    nums = [int(x*d) for x in v]
    divisor = gcd(*nums)
    if not divisor:
        return tuple(nums)
    if next(x for x in nums if x) < 0:
        divisor = -divisor
    return tuple(x//divisor for x in nums)


@lru_cache(None)
def add_row(space, row):
    rows = [list(r) for r in space + (row,)]
    n = 0
    for j in range(4):
        i = next((i for i in range(n,len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[n], rows[i] = rows[i], rows[n]
        pivot = rows[n]
        for k,other in enumerate(rows):
            if k != n and other[j]:
                rows[k] = list(primitive(tuple(pivot[j]*u-other[j]*v for u,v in zip(other,pivot))))
        n += 1
    return tuple(primitive(r) for r in rows[:n])


def solution(space):
    if len(space)!=3 or ONE in space:
        return None
    return tuple(F(-row[-1], row[i]) for i,row in enumerate(space))


def eval_at(form,v):
    return sum(a*b for a,b in zip(form,(*v,1)))


def vertices(space):
    corners=set()
    for extra in combinations(GAPS, 3-len(space)):
        s=space
        for row in extra:
            s=add_row(s,row)
        v=solution(s)
        if v is not None and min(eval_at(g,v) for g in GAPS)>=0:
            corners.add(v)
    if not corners or any(all(eval_at(g,v)==0 for v in corners) for g in GAPS):
        return ()
    return tuple(sorted(corners))


def classify():
    states={((), ())}
    for f in CHORDS:
        updated=set()
        for space,reps in states:
            if len(reps)<3:
                updated.add((space,(*reps,f)))
            for r in reps:
                for eq in (tuple(a-b for a,b in zip(f,r)), tuple(a+b-c for a,b,c in zip(f,r,ONE))):
                    s=add_row(space,eq)
                    if ONE not in s:
                        updated.add((s,reps))
        states=updated
    return sorted({s for s,_ in states if vertices(s)},key=lambda x:(len(x),x))


def maximal(spaces):
    unrestricted=[]
    for s in spaces:
        if any(all(add_row(s,r)==s for r in larger) for larger in unrestricted):
            continue
        unrestricted.append(s)
    return unrestricted


def show():
    spaces=classify()
    tops=maximal(spaces)
    print(json.dumps({'all_feasible_ranks':dict(Counter(map(len,spaces))), 'maximal_feasible_ranks':dict(Counter(map(len,tops)))},sort_keys=True))
    for s in tops:
        print(json.dumps({'equations':s,'vertices':[[str(x) for x in (*v,eval_at(GAPS[3],v))] for v in vertices(s)]}))


if __name__=='__main__':
    show()
