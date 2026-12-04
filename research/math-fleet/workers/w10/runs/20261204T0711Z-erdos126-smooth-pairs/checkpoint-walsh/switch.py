"""Exact integer Walsh character switches of nine 37-smooth eight-sets."""
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from math import gcd
import json

P = Path(__file__).resolve().parent
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def smooth_values(limit):
    pool = {1}
    for p in PRIMES:
        prior = tuple(pool)
        power = p
        while power <= limit:
            pool.update(x * power for x in prior if x * power <= limit)
            power *= p
    return pool


def reconstruct(directions):
    n = len(directions) + 1
    E = {int(h): {} for h in directions}
    for h, t in directions.items():
        for row in t['edges']:
            x, y = row['edge']
            assert x ^ y == int(h)
            E[int(h)][x] = E[int(h)][y] = row['sum']
    for h,k in combinations(range(1,n),2):
        for x in range(n):
            if E[h][x]+E[h][x^k] != E[k][x]+E[k][x^h]:
                raise ValueError('incompatible directions')
    A = [Fraction(E[1][x]+E[2][x]-E[3][x^1], 2) for x in range(n)]
    assert all(A[x]+A[x^h] == E[h][x] for x in range(n) for h in range(1,n))
    return A


def test(A, smooth):
    valid = []
    tested = 0
    for others in combinations(A[1:],3):
        plus = [A[0], *others]
        minus = [x for x in A if x not in plus]
        lo, hi = 1-min(plus), min(minus)-1
        plus_sums = [a+b for a,b in combinations(plus,2)]
        minus_sums = [a+b for a,b in combinations(minus,2)]
        # Enumerate the next value of the first changed edge, guaranteeing exhaustiveness.
        s = plus_sums[0]
        shifts = [(z-s)//2 for z in smooth if (z-s)%2==0 and 2*lo<=z-s<=2*hi]
        for d in shifts:
            if not d:
                continue
            tested += 1
            if any(x+2*d not in smooth for x in plus_sums) or any(x-2*d not in smooth for x in minus_sums):
                continue
            new = tuple(sorted([x+d for x in plus]+[x-d for x in minus]))
            if len(set(new)) != 8 or new == tuple(A):
                continue
            g = gcd(*new)
            primitive = [x//g for x in new]
            assert all(a+b in smooth for a,b in combinations(primitive,2))
            valid.append(dict(plus=plus,shift=d,primitive=primitive))
    return dict(original=A,partitions=35,nonzero_first_smooth_shifts=tested,solutions=valid)


def main():
    match = json.loads((P/'matched.json').read_text())['chosen']
    directions = match['explicit_faces']['directions']
    A = reconstruct(directions)
    assert A == match['primitive_eight']
    directions['1']['edges'][0]['sum'] += 1
    try:
        reconstruct(directions)
    except ValueError:
        rejected = True
    else:
        raise AssertionError('one altered directional label was accepted')
    all_A = [r['vertices'] for r in json.loads((P/'eight_inputs.json').read_text())['examples']]
    limit = 4*max(map(max,all_A))
    smooth = smooth_values(limit)
    rows = [test(A,smooth) for A in all_A]
    out = dict(smooth_bound=37, largest_smooth_value_needed_below=limit, directional_reconstruction=list(map(int,A)),
               altered_direction_rejected=rejected, seeds=len(rows), partitions=sum(r['partitions'] for r in rows),
               nonzero_shifts_after_first_smooth_filter=sum(r['nonzero_first_smooth_shifts'] for r in rows),
               nonidentity_solutions=sum(len(r['solutions']) for r in rows), rows=rows)
    (P/'switch.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k!='rows'})


if __name__=='__main__':
    main()
