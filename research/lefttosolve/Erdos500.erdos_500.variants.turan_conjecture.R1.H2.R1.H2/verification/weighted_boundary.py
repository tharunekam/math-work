"""Exact certificate for unequal class sizes in the nine-vertex obstruction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
import json
from pathlib import Path

from anchored_obstruction import (ALLOWED, BOUNDARY, EDGES, HEAVY, INNER, LIGHT,
                                  PAIRS, QUARTETS, edge_count, name, pair_extensions)

LIGHT_SIZES = (564, 1081, 1081, 690)
HEAVY_SIZES = (237, 237, 395, 120, 288)
SIZES = LIGHT_SIZES + HEAVY_SIZES
COST = 122974560


def coefficient(triple):
    return prod(SIZES[i] for i in triple)


def completions(boundary):
    """Generate every clean graph with these fixed two- and three-heavy faces."""
    options = [pair_extensions(boundary, p) for p in PAIRS]
    for rows in product(*options):
        middle = {(*p, h) for p, row in zip(PAIRS, rows) for h in row}
        inner_options = []
        for t in INNER:
            counts = [sum((*p, h) in middle for p in combinations(t,2)) for h in HEAVY]
            inner_options.append([v for v in (0, 1) if all(n+v in ALLOWED for n in counts)])
        for bits in product(*inner_options):
            if sum(bits) in ALLOWED:
                graph = boundary | middle | {t for t,b in zip(INNER,bits) if b}
                assert all(edge_count(graph, q) in ALLOWED for q in QUARTETS)
                yield graph


def main():
    fixed = {t for t in EDGES if all(v in HEAVY for v in t)}
    assert all(edge_count(fixed,q) in ALLOWED for q in combinations(HEAVY,4))
    profile_choices = []
    for a in LIGHT:
        row = []
        triples = [(a,i,j) for i,j in combinations(HEAVY,2)]
        baseline = EDGES & set(triples)
        for bits in product((0,1), repeat=len(triples)):
            section = frozenset(t for t,b in zip(triples,bits) if b)
            if all(edge_count(fixed|section,(a,*q)) in ALLOWED for q in combinations(HEAVY,3)):
                row.append((sum(map(coefficient,section^baseline)),section))
        profile_choices.append(row)
    counts = Counter()
    best = None
    attainers = []
    least_above = None
    middle_costs = set()
    for profiles in product(*profile_choices):
        counts['profile_tuples'] += 1
        cost = sum(v for v,_ in profiles)
        if cost > COST:
            if least_above is None or cost < least_above:
                least_above = cost
            continue
        key = 'below' if cost < COST else 'equal'
        counts['profile_tuples_'+key] += 1
        boundary = fixed.union(*(p for _,p in profiles))
        count = 0
        for graph in completions(boundary):
            count += 1
            delta = graph ^ EDGES
            assert cost == sum(coefficient(t) for t in delta if t in BOUNDARY)
            vector = tuple(sum(coefficient(t) for t in delta if sum(v in HEAVY for v in t)==s)
                           for s in (2,1,0))
            middle_costs.add(vector[1])
            if best is None or vector < best:
                best = vector
                attainers = []
            if best == vector:
                attainers.append(sorted(name(t) for t in delta))
        if count:
            counts['extendible_'+key] += 1
        counts['clean_graphs_'+key] += count
    assert all(len(row)==28 for row in profile_choices) and counts['profile_tuples']==28**4
    assert counts['clean_graphs_below']==0 and counts['clean_graphs_equal']>0
    assert best[0] == COST
    # A changed all-heavy triple alone costs at least COST*q*M^2 when M>=19*q.
    least_heavy = min(map(coefficient,combinations(HEAVY,3)))
    assert 19*least_heavy >= COST
    bound = Fraction(prod(LIGHT_SIZES)*sum(HEAVY_SIZES)**8,54*COST**4)
    assert bound < Fraction(26041,100)
    gap = least_above - COST
    middle_gap = min(b for b in middle_costs if b > best[1]) - best[1]
    ratio = 1
    while (least_heavy * ratio**3 < COST*ratio**2 + best[1]*ratio + best[2] or
           gap * ratio**2 < best[1]*ratio + best[2] or middle_gap*ratio < best[2]):
        ratio += 1
    report = dict(light_sizes=LIGHT_SIZES,heavy_sizes=HEAVY_SIZES,
                  valid_profiles_per_light=[len(s) for s in profile_choices],
                  counts=dict(sorted(counts.items())),minimum_boundary_cost=COST,
                  minimum_all_heavy_coefficient=least_heavy,
                  next_profile_cost=least_above, next_middle_cost_gap=middle_gap,
                  sufficient_ratio_for_exact_distance=ratio,
                  lexicographic_minimum=best,lexicographic_attainers=attainers,
                  quartic_bound=str(bound))
    print(json.dumps(report,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
