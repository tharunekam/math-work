"""Verify every negation-invariant subset in the listed small prime fields."""
from itertools import combinations_with_replacement

def classified(p):
    pairs = (p-1)//2
    middle = {0} | {x for x in range(p) if p<3*x<2*p}
    dilates = {tuple(sorted(d*x%p for x in middle)) for d in range(1,p)}
    rows = maxima = 0
    best = 1+(p+1)//3
    for mask in range(1<<pairs):
        T = {v for x in range(1,pairs+1) if mask>>(x-1)&1 for v in (x,p-x)}
        free = all((a+b)%p not in T for a in T for b in T)
        for zero in (False,True):
            S = sorted(T|({0} if zero else set()))
            seen = set()
            unique = True
            for a,b,c in combinations_with_replacement(S,3):
                sig = ((a+b+c)%p,(a*a+b*b+c*c)%p,(a**4+b**4+c**4)%p)
                if sig in seen:
                    unique = False
                    break
                seen.add(sig)
            assert unique==free
            if unique:
                assert len(S)<=best
                if len(S)==best:
                    maxima+=1
                    if p%3==2:
                        assert tuple(S) in dilates
            rows+=1
    return rows,maxima

if __name__=="__main__":
    for p in (5,7,11,13,17,19,23):
        print(p,*classified(p))
