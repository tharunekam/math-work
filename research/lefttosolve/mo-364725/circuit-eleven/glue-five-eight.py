"""Glue the minimum binary and ternary physical circuits at their unique common chamber."""
from collections import Counter
from itertools import combinations, permutations
from math import gcd
from functools import reduce
import json


def determinant(matrix):
    a = [list(row) for row in matrix]
    prev = 1
    orientation = 1
    for k in range(len(a)-1):
        i = next((i for i in range(k, len(a)) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[i], a[k] = a[k], a[i]
            orientation *= -1
        pivot = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                value, remainder = divmod(pivot*a[i][j]-a[i][k]*a[k][j], prev)
                assert not remainder
                a[i][j] = value
        prev = pivot
    return orientation*a[-1][-1]


def entry(r, c):
    x = r ^ c
    if r & c != r or x.bit_count() != 1:
        return 0
    return -1 if (r & (x-1)).bit_count() % 2 else 1


def erase_one_minors(rows, columns):
    assert len(rows)+1 == len(columns)
    a = [[entry(r,c) for c in columns] for r in rows]
    return [determinant([row[:j]+row[j+1:] for row in a]) for j in range(len(columns))]


def members(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def mask(items):
    return sum(1<<i for i in items)


def remap(x, perm):
    return mask(perm[i] for i in members(x))


def binary_pentagon():
    triple = [mask(((j+0)%5,(j+1)%5,(j+2)%5)) for j in range(5)]
    ridges = [triple[j]&triple[(j+1)%5] for j in range(5)]
    complete = {(tuple(sorted(remap(r,p) for r in ridges)),tuple(sorted(remap(c,p) for c in triple)))
                for p in permutations(range(5))}
    lower = sorted(mask(v) for v in combinations(range(5),2))
    upper = sorted(mask(v) for v in combinations(range(5),3))
    actual = set()
    for rr in combinations(lower,5):
        for cc in combinations(upper,5):
            a = [[entry(r,c) for c in cc] for r in rr]
            if any(sum(map(abs,row))<2 for row in a):
                continue
            if any(sum(map(abs,col))<2 for col in zip(*a)):
                continue
            if abs(determinant(a))==2:
                actual.add((rr,cc))
    assert actual == complete
    return ridges,triple,len(complete)


def main():
    rb,cb,orbit = binary_pentagon()
    # The only cubic-divisible eight-square in the complete all-ground reduced census.
    rt = [41,49,52,74,82,84,100,104]
    ct = [116,53,57,86,90,105,106,108]
    assert abs(determinant([[entry(r,c) for c in ct] for r in rt]))==3
    h = cb[0]
    counts=Counter()
    index_hist = Counter()
    no_unit=[]
    for ht in ct:
        for shared in combinations(members(h),2):
            for target in permutations(members(ht),2):
                phi = dict(zip(shared,target))
                phi.update(zip([i for i in range(5) if i not in phi], range(7,10)))
                base = (remap(h,phi) | ht)
                bconst = base ^ remap(h,phi)
                tconst = base ^ ht
                b_rows = {remap(r,phi)|bconst for r in rb}
                t_rows = {r|tconst for r in rt}
                b_cols = {remap(c,phi)|bconst for c in cb}
                t_cols = {c|tconst for c in ct}
                assert b_cols & t_cols == {base}
                counts["placements"]+=1
                rows=sorted(b_rows|t_rows)
                cols=sorted(b_cols|t_cols)
                if len(rows)!=11:
                    continue
                counts["eleven_rows"]+=1
                minors=erase_one_minors(rows,cols)
                if min(map(abs,minors))==0:
                    counts["not_a_circuit"]+=1
                    continue
                g=reduce(gcd,minors)
                smallest=min(abs(x)//g for x in minors)
                index_hist[str(smallest)]+=1
                if smallest!=1:
                    no_unit.append({"rows":rows,"columns":cols,"minors":minors})
    print(json.dumps({"binary_squares_on_five":orbit,"ternary_core_rows":rt,"ternary_core_columns":ct,
                      "counts":dict(counts),"smallest_intrinsic_deletion_index":dict(index_hist),
                      "nonunit_circuits":no_unit},sort_keys=True))
    assert not no_unit


if __name__=="__main__":
    main()
