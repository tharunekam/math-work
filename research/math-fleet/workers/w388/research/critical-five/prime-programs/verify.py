"""Exact rational certificate for seven thin-strip prime matching programs."""
from fractions import Fraction as F
from itertools import pairwise
from math import isqrt

programs = [
    (5, 11, (5,-5), 1),
    (15, 19, (15,5,-15), 2),
    (20, 29, (20,10,-10,-20), 3),
    (35, 41, (35,25,5,-5,-25,-35), 5),
    (45, 50, (45,35,15,5,-15,-25,-45), 6),
    (50, 59, (50,40,20,10,-10,-20,-40,-50), 6),
    (59, 61, (50,40,20,10,-10,-20,-40,-50), 7),
]

def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))

def audit():
    gains=F(0)
    ranges={1:[],-1:[]}
    for lo,hi,slopes,cost in programs:
        small=[p for p in range(2,hi) if prime(p) and p%5 in {2,3}]
        danger=[n for n in range(1,hi) if n%5 and all(n%p for p in small)]
        assert len(danger)==cost
        assert len(slopes)==len(set(slopes))
        assert all((s-slopes[0])%10==0 and abs(s)<=lo and 11*abs(s)>=hi for s in slopes)
        indices=[(s-slopes[0])//10 for s in slopes]
        for p in range(2,len(indices)+1):
            if prime(p) and p not in {2,5}:
                assert len({k%p for k in indices})<p
        gains+=(F(1,lo)-F(1,hi))*(len(slopes)-cost)
        for s in slopes:
            a=abs(s)
            ranges[1 if s>0 else -1].append((F(a,hi),F(a,lo),F(2,a)))
    peaks=[]
    for intervals in ranges.values():
        endpoints=sorted({t for R in intervals for t in R[:2]})
        peaks.append(max(sum(w for l,r,w in intervals if l<(a+b)/2<r)
                         for a,b in pairwise(endpoints)))
    bound=F(2,5)/(1-gains)
    assert peaks==[F(2441,3150)]*2
    assert gains==F(854766930659,5634437123700)
    assert bound==F(2253774849480,4779670193041) and bound>F(47,100)
    return {'target_loads':tuple(map(str,peaks)), 'gain':str(gains), 'lower_slope':str(bound)}

if __name__=='__main__':
    print(audit())
