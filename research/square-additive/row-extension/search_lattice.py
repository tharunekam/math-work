"""Search the signed span of table-27 row points on all twenty triple quotients."""

import argparse
import hashlib
import json
import re
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path


def square_root(n):
    if n < 0:
        return None
    n = Fraction(n)
    r = Fraction(isqrt(n.numerator), isqrt(n.denominator))
    return r if r*r == n else None


def group(curve, p=None):
    a2 = sum(curve)
    a4 = sum(b*c for b,c in combinations(curve, 2))
    if p is not None:
        reciprocals = [0] + [pow(i,-1,p) for i in range(1,p)]

    def add(a,b):
        if a is None:
            return b
        if b is None:
            return a
        x,y = a
        u,v = b
        if x == u:
            if y != v or y == 0:
                return None
            numerator,denominator = 3*x*x+2*a2*x+a4, 2*y
        else:
            numerator,denominator = v-y, u-x
        if p is None:
            slope = Fraction(numerator,denominator)
            xx = slope*slope - a2 - x - u
            return xx, slope*(x-xx)-y
        slope = numerator * reciprocals[denominator % p] % p
        xx = (slope*slope-a2-x-u) % p
        return xx, (slope*(x-xx)-y) % p
    return add


def multiples(add, pt, bound, p=None):
    positive = [None]
    for _ in range(bound):
        positive.append(add(positive[-1], pt))
    def neg(q):
        if q is not None:
            x,y=q
            return x, -y if p is None else -y % p
    return [neg(q) for q in positive[:0:-1]] + positive


def partial_sums(tables, add):
    points = [None]
    for t in tables:
        points = [add(x,y) for x in points for y in t]
    return points


def coefficients(code, dimension, bound):
    result = []
    for _ in range(dimension):
        code, remainder = divmod(code, 2*bound+1)
        result.append(remainder-bound)
    return list(reversed(result))


def curve_search(rows, columns, triple, bound):
    curve = [columns[j] for j in triple]
    indices, points = [], []
    for i,row in enumerate(rows):
        roots = [square_root(row+b) for b in curve]
        if all(r is not None for r in roots):
            indices.append(i)
            points.append((row, int(prod(roots))))
    h = len(points)
    width = (2*bound+1)**(h-h//2)
    n = (2*bound+1)**h
    # Negating a coefficient vector preserves its abscissa.
    candidates = range(n//2+1, n)
    prime_counts = []
    for p in range(601,3000):
        if any(p % d == 0 for d in range(2,isqrt(p)+1)):
            continue
        if len(set(b%p for b in curve)) != 3:
            continue
        add = group([b%p for b in curve], p)
        tables = [multiples(add,(x%p,y%p),bound,p) for x,y in points]
        left = partial_sums(tables[:h//2], add)
        right = partial_sums(tables[h//2:], add)
        squares = {x*x % p for x in range(p)}
        accepted = {x for x in range(p) if all((x+b)%p in squares for b in columns)}
        survivors = []
        for code in candidates:
            u,v = divmod(code,width)
            pt = add(left[u],right[v])
            if pt is None or pt[0] in accepted:
                survivors.append(code)
        candidates = survivors
        prime_counts.append([p,len(candidates)])
        if len(prime_counts) == 24:
            break

    add = group(curve)
    tables = [multiples(add,pt,bound) for pt in points]
    finite, infinity, failed = {},0,0
    primitive_relations = []
    for code in candidates:
        vector = coefficients(code,h,bound)
        pt = None
        for table,k in zip(tables,vector,strict=True):
            pt = add(pt,table[k+bound])
        if pt is None:
            infinity += 1
            if gcd(*vector) == 1:
                primitive_relations.append(vector)
            continue
        x,y = pt
        assert y*y == prod(x+b for b in curve)
        roots = [square_root(x+b) for b in columns]
        if any(r is None for r in roots):
            failed += 1
            continue
        assert all(r*r == x+b for r,b in zip(roots,columns,strict=True))
        key = str(x)
        if key not in finite:
            finite[key] = {'first_vector':vector,'count':0,'known_row':x in rows}
        finite[key]['count'] += 1
    return {'anchor_columns':[j+1 for j in triple],'generating_rows':[i+1 for i in indices],
            'nonzero_sign_pairs':n//2,'prime_survivor_counts':prime_counts,
            'primitive_identity_relations':primitive_relations,
            'exact_infinities':infinity,'exact_non_square_rejections':failed,
            'exact_square_abscissas':finite}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=8)
    parser.add_argument('--table', type=Path, default=Path(__file__).with_name('catalog27-source.txt'))
    parser.add_argument('--all-tables', action='store_true')
    args = parser.parse_args()
    assert args.bound > 0
    raw = args.table.read_bytes()
    if args.all_tables:
        digest = 'a184bc15438a15ce1a94c62bd42c436f7548f1ea4649a5d72c7b6c37ba1f6023'
        table_ids = list(range(27,56))
    else:
        digest = '2d00e6910c44600f8928dc983381d86d24cf085d4223f45232799c7234a14a57'
        table_ids = [27]
    assert hashlib.sha256(raw).hexdigest() == digest
    indexed = {}
    for q, aa, bb, i, j in re.findall(rb'^  (\d+) ([0-9,]+) \| ([0-9,]+) \| (\d+),(\d+)\r?$', raw, re.MULTILINE):
        rows,cols = ([int(z) for z in group.split(b',')] for group in (aa,bb))
        defects = [(r+1,c+1) for r,a in enumerate(rows) for c,b in enumerate(cols) if square_root(a+b) is None]
        assert defects == [(int(i),int(j))] and len(set(rows)) == len(set(cols)) == 5
        assert int(q) not in indexed
        indexed[int(q)] = rows,cols
    assert sorted(indexed) == table_ids
    result = {'coefficient_absolute_bound':args.bound, 'tables':{}}
    for q in table_ids:
        rows,cols = indexed[q]
        orientations = {}
        for orientation,A,B in [('original',rows,cols),('transposed',cols,rows)]:
            parts = [curve_search(A,B,triple,args.bound) for triple in combinations(range(5),3)]
            orientations[orientation] = parts
        result['tables'][str(q)] = orientations
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
