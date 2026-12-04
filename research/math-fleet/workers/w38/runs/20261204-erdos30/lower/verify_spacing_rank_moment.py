"""Exact checks of spacing ranks, their projective interpretation and (1)–(4)."""
from collections import Counter
from itertools import combinations
from math import gcd
import json
from verify_singer_orbit_grid_separation import singer_cycle


def check_cycle(v, positions):
    marks = sorted(positions)
    n = len(marks)
    doubled = marks + [i + v for i in marks]
    gaps = [[doubled[i+k]-marks[i] for i in range(n)] for k in range(1,n+1)]
    all_d = [g for row in gaps[:-1] for g in row]
    perfect = sorted(all_d) == list(range(1,v))
    if perfect:
        ranks = {d:k for k, row in enumerate(gaps[:-1],1) for d in row}
    membership = set(marks)
    counts = [0]*v
    for length in range(v+1):
        values = [max(n*length-v*j,0)**8 for j in range(n+2)]
        weights = [values[k-1]-2*values[k]+values[k+1] for k in range(1,n+1)]
        assert min(weights) >= 0
        excess = [sum(max(g-length,0) for g in row) for row in gaps]
        for k, e in enumerate(excess,1):
            assert e == sum(max(k-z,0) for z in counts)
            assert (min(counts)<k) == (max(gaps[k-1])>length) if length else True
        numerator = sum(values[z] for z in counts)
        assert numerator == sum(a*b for a,b in zip(excess,weights))
        if perfect:
            assert numerator == sum((d-length)*weights[ranks[d]-1] for d in range(length+1,v)) + n*(v-length)*weights[-1]
        if length<v:
            counts = [old + int((t+length+1)%v in membership) for t,old in enumerate(counts)]
    return ranks if perfect else None


def main():
    arbitrary = 0
    for v in range(2,9):
        for n in range(1,v+1):
            for marks in combinations(range(v),n):
                check_cycle(v,marks)
                arbitrary += 1
    q, _, polynomial, normalize, orbit = singer_cycle(3)
    v = len(orbit)
    unit_checks = rank_checks = 0
    for unit in range(1,v):
        if gcd(unit,v) != 1:
            continue
        sequence = [orbit[(unit*j)%v] for j in range(v)]
        # z=0 defines one projective line; P_0 has coordinates [1,0,0].
        marks = [j for j,p in enumerate(sequence) if p[2]==0]
        ranks = check_cycle(v,marks)
        assert ranks is not None
        counts = Counter()
        for d,(_,y,z) in enumerate(sequence[1:],1):
            # The pencil label is the direction of (y,z) in the quotient by P_0.
            pencil_line = normalize((0,y,z))
            counts[pencil_line] += 1
            assert ranks[d] == counts[pencil_line]
            rank_checks += 1
        assert len(counts) == q+1 and set(counts.values()) == {q}
        unit_checks += 1
    print(json.dumps({'arbitrary_nonempty_subsets':arbitrary,'arbitrary_cycle_orders':'2..8',
        'tested_window_lengths':'all integers 0..v','arithmetic':'integer, moments scaled by v^8',
        'singer_plane_order':q,'singer_cycle_order':v,'extension_polynomial_low_coefficients':polynomial,
        'unit_generator_checks':unit_checks,'independent_projective_rank_checks':rank_checks},indent=2))

if __name__=='__main__':
    main()
