"""Exact relaxation of the repeated-41 two-forest Euler identity."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

FIXED = (3,5,7,13,127,163,1303,3301,3361,8191)
ARMS = ((), (26407,), (53791,), (26407,131071,166783),
        (26407,131071,262111,524287), (53791,41983), (53791,107581))

def E(s):
    return prod((F(p+1,p) for p in s), start=F(1))

def bits(s):
    return sum(((p+1)&-(p+1)).bit_length()-1 for p in s)

def round_a(x):
    return x+(2-x)%4

def groups(K):
    gs=[{p} for p in sorted(K)]
    for p in sorted(K):
        for q in sorted(K):
            if (p+1)%q==0:
                g=next(g for g in gs if p in g)
                h=next(g for g in gs if q in g)
                if g is not h:
                    g.update(h); gs.remove(h)
    core=next(g for g in gs if 5 in g)
    assert {3,5}<=core
    gs.remove(core)
    return sorted(gs,key=min)

def subsets_by_groups(K):
    gs=groups(K)
    return [frozenset().union(*(gs[i] for i in range(len(gs)) if m>>i&1))
            for m in range(1<<len(gs))]

def subsets_by_edges(K):
    # Independently enumerate every assignment of individual known primes.
    candidates=sorted(K-{3,5})
    return [frozenset(T) for j in range(len(candidates)+1)
            for T in combinations(candidates,j)
            if all((p in T)==(q in T) for p in K for q in K if (p+1)%q==0)]

def replay(K, assignments, independent=False):
    opts=[(T,E(T),2/E(K-T),bits(K-T)) for T in assignments]
    assert all(1<=L<U<=F(5,4) for T,L,U,c in opts)
    best=None;first=None;witnesses=[];z=1;d=0
    while True:
        # Every admissible 2^b > 41^d, and the binary forest contains 3,5.
        if best is not None and round_a(z.bit_length()+2)>=best:
            return first,best,d,sorted(witnesses)
        for T,L,U,c in opts:
            if independent:
                # With 1 < 2^b/z < 5/4, only the next power of two can work.
                b=z.bit_length()
                ok=(L.numerator*z < (1<<b)*L.denominator and
                    (1<<b)*U.denominator < U.numerator*z)
            else:
                # Find the first dyadic value strictly greater than L*z.
                b=(L.numerator*z//L.denominator).bit_length()
                ok=(1<<b)*U.denominator < U.numerator*z
            if not ok: continue
            if first is None: first=d
            a=round_a(b-1+c)
            w=(d,b,c,tuple(sorted(T)))
            if best is None or a<best: best=a; witnesses=[w]
            elif a==best: witnesses.append(w)
        d+=1;z*=41
        assert d<=50000

if __name__=='__main__':
    for arm in ARMS:
        K=set(FIXED+arm)
        A=subsets_by_groups(K); B=subsets_by_edges(K)
        assert set(A)==set(B) and len(A)==len(B)
        r=replay(K,A); s=replay(K,B,True)
        assert r==s
        print(f'arm={arm} assignments={len(A)} min_D={r[0]} min_a={r[1]} stop_D={r[2]} witnesses={r[3]}')
