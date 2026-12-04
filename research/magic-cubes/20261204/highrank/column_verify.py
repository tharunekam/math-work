"""Exact section and additive-grid verification, with optional exhaustive control."""
import argparse
import itertools
import math
from collections import Counter, defaultdict
from fractions import Fraction as F
from sympy import integer_nthroot


def add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    a, b = q
    if x == a and y == -b:
        return None
    slope = (3*x*x)/(2*y) if p == q else (b-y)/(a-x)
    new_x = slope*slope - x-a
    return new_x, slope*(x-new_x)-y


def mul(n, point):
    if n < 0:
        return mul(-n, (point[0], -point[1]))
    acc = None
    while n:
        if n & 1:
            acc = add(acc, point)
        n //= 2
        if n:
            point = add(point, point)
    return acc


def root(r):
    if r == 0:
        return F(0)
    n, nok = integer_nthroot(abs(r.numerator), 3)
    if not nok:
        return None
    d, dok = integer_nthroot(r.denominator, 3)
    return F(n if r > 0 else -n, d) if dok else None


def check(triple, indices):
    A, B, C = triple
    x, y = F(B,A), F(C,A)
    v = (1 - y**3)/(x**3-y**3)
    D = v*(1-v)
    b = v*x**3
    P = -4*D, 4*D*(2*v-1)
    Q = -4*D*x*y, 4*D*(2*b-1)
    def is_point(p):
        return p is None or p[1]**2==p[0]**3+16*D**2
    assert is_point(P) and is_point(Q)
    stats = Counter()
    matches = {}
    for n,m in indices:
        S = add(mul(n,P), mul(m,Q))
        assert is_point(S)
        if S is None:
            stats['infinity'] += 1
            continue
        w = (S[1]+4*D)/(8*D)
        if w in (0,1,v,b):
            stats['degenerate'] += 1
            continue
        ratio = root((b-v)/(w-v))
        if ratio is None:
            stats['noncube'] += 1
            continue
        r = root(w/v)
        s = root((1-w)/(1-v))
        assert r is not None and s is not None
        col = (ratio,ratio*r,ratio*s)
        for i, h in enumerate((F(1),x,y)):
            assert col[i]**3-col[0]**3 == h**3-1
        stats['signed match'] += 1
        if min(col)>0 and len(set(col+(F(1),x,y)))==6:
            matches[col] = (n,m)
            stats['positive distinct match'] += 1
    grids = 0
    for u,t in itertools.combinations(matches,2):
        cells = (F(1),x,y)+u+t
        if len(set(cells)) != 9:
            continue
        assert all(cells[3*j+i]**3+cells[0]**3 == cells[3*j]**3+cells[i]**3
                   for i in range(3) for j in range(3))
        print("GRID",triple,*cells,flush=True)
        grids += 1
    stats['grids'] += grids
    return stats,matches


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('file')
    parser.add_argument('--control', type=int, default=0)
    parser.add_argument('--radius', type=int, default=9)
    args=parser.parse_args()
    data = defaultdict(list)
    with open(args.file) as source:
        for line in source:
            A,B,C,n,m = map(int,line.split())
            data[(A,B,C)].append((n,m))
    totals = Counter()
    positive_triples = 0
    for triple, indices in data.items():
        stats, matches = check(triple,indices)
        totals.update(stats)
        if matches:
            positive_triples += 1
            print("positive first-column matches", triple, sorted(matches.values()))
    print("totals",dict(sorted(totals.items())),"positive first-column triples",positive_triples)
    if args.control:
        r=args.radius
        all_indices=[(n,m) for n in range(-r,r+1) for m in range(-r,r+1)
                     if abs(n)+abs(m)<=r and (n+m)%3==1 and (n,m) not in ((1,0),(0,1))]
        exact = Counter()
        checked = 0
        for triple in itertools.combinations(range(1,args.control+1),3):
            if math.gcd(*triple)>1: continue
            checked += 1
            full,mf = check(triple,all_indices)
            filtered,ms=check(triple,data[triple])
            assert full['signed match']==filtered['signed match'] and mf==ms
            exact.update(full)
        print("unfiltered control height",args.control,"primitive triples",checked,
              "unfiltered sections",checked*len(all_indices),"counts",dict(sorted(exact.items())))


if __name__ == '__main__':
    main()
