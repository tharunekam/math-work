"""Independently check the eight exact rectangles and the unsieved (17,31) control."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path


def square(value):
    return value >= 0 and isqrt(value) ** 2 == value


def rational_square(x):
    return x >= 0 and square(x.numerator) and square(x.denominator)


def direct_one(x, y, qmax):
    A, B = 2*x*x, 2*y*y
    labels = []
    for q in range(1, qmax + 1):
        qq = q*q
        delta = (B-A)*qq
        for left in range(1, isqrt(delta)+1):
            if delta % left:
                continue
            right = delta // left
            if (left+right) % 2:
                continue
            u = (right-left)//2
            if gcd(u,q) != 1:
                continue
            top = u*u - A*qq
            if q==1 and top in (A,B):
                continue
            labels.append((top,qq))
    assert len(set(labels)) == len(labels)
    # No residue filters in this independent control.
    edges = [set() for _ in labels]
    for i, (n, qi) in enumerate(labels):
        for j in range(i, len(labels)):
            m, qj = labels[j]
            if square(n*qj + m*qi):
                edges[i].add(j)
                edges[j].add(i)
    ecount = (sum(map(len,edges)) + sum(i in adj for i,adj in enumerate(edges))) // 2
    common = {}
    for r, adj in enumerate(edges):
        for a,b in combinations(sorted(adj),2):
            common.setdefault((a,b),set()).add(r)
    rects = set()
    for (a,b), neighbours in common.items():
        for rows in combinations(sorted(neighbours),3):
            rects.add((tuple(sorted(Fraction(*labels[j]) for j in rows)),
                       tuple(sorted(Fraction(*labels[j]) for j in (a,b)))))
    return len(labels), ecount, rects


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--raw', type=Path, required=True)
    cli.add_argument('--records', type=Path, required=True)
    args = cli.parse_args()
    records = json.loads(args.records.read_bytes())
    pairs = {(x,y) for y in range(2,1001) for x in range(1,y) if gcd(x,y)==1
             and (x*x+y*y)%2==0 and square((x*x+y*y)//2)}
    stats, rectangle = {}, {}
    for line in args.raw.read_text().splitlines():
        kind,x,y,*fields = line.split()
        key = int(x),int(y)
        assert key in pairs
        if kind == 'seed':
            assert key not in stats
            stats[key] = list(map(int,fields))
        else:
            assert kind == 'rectangle'
            u = list(map(Fraction,fields))
            rectangle.setdefault(key,[]).append((tuple(sorted(u[:3])),tuple(sorted(u[3:]))))
    assert len(pairs)==127 and pairs==stats.keys()
    assert sum(z[-1] for z in stats.values())==len(records)==8
    assert all(z[-1]==len(rectangle.get(k,[])) for k,z in stats.items())
    assert all(len(v)==1 for v in rectangle.values())
    for marks, roots, meta in records:
        key = tuple(meta['diagonal_seed'])
        x,y = key
        R,C = rectangle[key][0]
        a,b = Fraction(2*x*x), Fraction(2*y*y)
        five = sorted((a,b,*R))
        four = sorted((a,b,*C))
        assert len(set(five))==5 and len(set(four))==4
        assert all(rational_square(i+j) for i in five for j in four)
        for t in (*R,*C):
            by_seed = t+a
            assert rational_square(by_seed)
            assert isqrt(by_seed.denominator) <= 240
        assert five == list(map(Fraction,meta['original_five_labels']))
        assert four == sorted(map(Fraction,meta['original_four_offsets']))
        anchor = Fraction(meta['anchor'])
        scale = Fraction(*meta['square_scale'])
        assert rational_square(scale) and gcd(*roots)==1
        assert sorted(roots)==roots and [v*v for v in roots]==[scale*(s+anchor) for s in five]
        assert {Fraction(v)**2-roots[0]**2 for v in marks} == {scale*(s-anchor) for s in four}
        assert all(rational_square(Fraction(v)**2-roots[0]**2+c*c) for v in marks for c in roots)
    n, edges, rows = direct_one(17,31,240)
    assert (n,edges) == (stats[17,31][0],stats[17,31][2])
    assert rows == set(rectangle[17,31])
    print(f'127 compatible seeds, eight verified rectangles and 160 exact squares in each coordinate system. '
          f'Unsieved control (17,31): {n} labels, {edges} loop-inclusive edges, one rectangle.')


if __name__ == '__main__':
    main()
