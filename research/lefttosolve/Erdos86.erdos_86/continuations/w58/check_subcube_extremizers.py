"""Exhaust all conjunction-row graph descriptions in dimensions one to four.

Independently generate every ordered, coordinate-labelled binary tree and
compare its active-row masks to all graphs achieving either sharp bound.
"""
from itertools import combinations, product
from math import comb, factorial
import json


def row_catalog(n, axis):
    mask = (1 << (1 << n)) - 1
    result = [(0,0)]
    for literals in product((-1,0,1), repeat=n-1):
        letters = list(literals); letters.insert(axis,-1)
        truth = mask; fixed = 0
        for i,sign in enumerate(letters):
            if sign>=0:
                fixed |= 1 << i
                truth &= sum(1<<x for x in range(1<<n) if (x>>i)&1 == sign)
        result.append((truth,fixed))
    return result


def labelled_trees(n):
    all_axes = tuple(range(n)); full = (1 << (1 << n)) - 1
    bit = [sum(1<<x for x in range(1<<n) if x>>i&1) for i in all_axes]
    def visit(axes, region):
        if not axes:
            yield {}; return
        for root in axes:
            remaining = tuple(i for i in axes if i!=root)
            for k in range(len(remaining)+1):
                for zero in combinations(remaining,k):
                    one = tuple(i for i in remaining if i not in zero)
                    for left in visit(zero,region & ~bit[root]):
                        for right in visit(one,region & bit[root]):
                            yield {root:region, **left, **right}
    return {tuple(tree[i] for i in all_axes) for tree in visit(all_axes,full)}


def audit(n):
    rows = [row_catalog(n,i) for i in range(n)]
    full = (1 << (1 << n)) - 1
    trees = labelled_trees(n)
    expected_trees = factorial(n)*comb(2*n,n)//(n+1)
    if len(trees)!=expected_trees:
        raise ValueError('generated tree count disagrees with Catalan enumeration')
    total=valid=equal=balanced=0
    min_gap=None
    h=(n+1).bit_length()-1; r=n+1-(1<<h)
    for marked in product(*rows):
        total+=1
        if any(a[0]&b[0] and not ((a[1]>>j&1) or (b[1]>>i&1))
               for i,a in enumerate(marked) for j,b in enumerate(marked) if i<j):
            continue
        valid+=1
        truth=tuple(a[0] for a in marked)
        intersections=[full]
        for t in truth:
            intersections += [s&t for s in intersections]
        # At x this counts one for each subset of the active directions.
        moment=sum(s.bit_count() for s in intersections)
        gap=(1<<n)*(n+1)-moment
        if gap<0 or (gap==0)!=(truth in trees):
            raise ValueError(('moment rigidity',n,marked,truth in trees,moment))
        mean_sum=sum(s.bit_count() for s in truth)
        mean_equal=(1<<h)*mean_sum==(1<<n)*(h*(1<<h)+r)
        if gap==0:
            equal+=1
            for i,a in enumerate(marked):
                for j,b in enumerate(marked):
                    if i!=j and bool(a[1]>>j&1) != (a[0]!=b[0] and a[0]&~b[0]==0):
                        raise ValueError('literal and strict-ancestor sets differ')
            levels={sum(t>>x&1 for t in truth) for x in range(1<<n)}
            if mean_equal!=(levels<={h,h+1}):
                raise ValueError('interpolation equality failed')
            balanced+=int(mean_equal)
        else:
            if mean_equal:
                raise ValueError('non-tree attained sharp mean')
            min_gap=gap if min_gap is None else min(min_gap,gap)
    if equal!=expected_trees or balanced!=factorial(n)*comb(1<<h,r):
        raise ValueError('equality class counts disagree with labelled tree shapes')
    return dict(n=n,all_families=total,square_free=valid,moment_extremizers=equal,
                mean_extremizers=balanced,smallest_positive_moment_deficit_numerator=min_gap,
                moment_denominator=1<<n)


if __name__=='__main__':
    print(json.dumps([audit(n) for n in range(1,5)],indent=2,sort_keys=True))
