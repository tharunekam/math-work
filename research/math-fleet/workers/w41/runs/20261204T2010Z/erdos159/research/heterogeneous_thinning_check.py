"""Enumerate the two independent sampling stages with exact rational probabilities."""

from collections import Counter
from fractions import Fraction as F
from itertools import chain, combinations
import hashlib
import json
from math import prod
from pathlib import Path
import platform


def subsets(S):
    S = sorted(S)
    return (frozenset(T) for T in chain.from_iterable(combinations(S, k) for k in range(len(S) + 1)))


def probability(sample, domain, rates):
    return prod((rates[v] if v in sample else 1 - rates[v] for v in domain), start=F(1))


def check_law(I, B, neighbors, t, r, counts):
    supports = {b: I & neighbors[b] for b in B}
    h = {b: prod((t[i] for i in supports[b]), start=F(1)) for b in B}
    assert 0 < r <= min(h.values()) and all(0 < v <= 1 for v in t.values())
    thinning = {b: r / h[b] for b in B}
    edges = [(b, c) for b, c in combinations(sorted(B), 2) if c in neighbors[b]]
    mass, retained_mean, edge_mean, anchor_mean = F(0), F(0), F(0), F(0)
    vertex_marg = Counter()
    edge_marg = Counter()
    for T in subsets(I):
        first = probability(T, I, t)
        if not first:
            continue
        eligible = {b for b in B if supports[b] <= T}
        for R in subsets(eligible):
            weight = first * probability(R, eligible, thinning)
            if not weight:
                continue
            surviving_edges = [e for e in edges if all(v in R for v in e)]
            # Realize the independent-set exchange, including overlapping deletions.
            survivors = R - {b for b, _ in surviving_edges}
            candidate = (I - T) | survivors
            assert all(not (neighbors[v] & candidate) for v in candidate)
            assert len(R) - len(surviving_edges) <= len(survivors) <= len(T)
            counts['positive_probability_outcomes'] += 1
            mass += weight
            retained_mean += weight * len(R)
            edge_mean += weight * len(surviving_edges)
            anchor_mean += weight * len(T)
            for b in R:
                vertex_marg[b] += weight
            for e in surviving_edges:
                edge_marg[e] += weight
    assert mass == 1 and retained_mean == len(B) * r and anchor_mean == sum(t.values())
    assert all(vertex_marg[b] == r for b in B)
    expected_excess = F(0)
    for e in edges:
        overlap = supports[e[0]] & supports[e[1]]
        assert len(overlap) <= 1
        this = r**2 / prod((t[i] for i in overlap), start=F(1))
        assert edge_marg[e] == this
        expected_excess += this - r**2
        counts['edge_marginal_checks'] += 1
        counts['shared_root_edge_marginals'] += bool(overlap)
        counts['strictly_positive_excess_marginals'] += this > r**2
    actual_excess = edge_mean - len(edges) * r**2
    assert actual_excess == expected_excess
    first_cap = r**2 / 2 * sum(sum(1/t[i] - 1 for i in supports[b]) for b in B)
    second_cap = r**2 / 2 * sum(1/h[b] - 1 for b in B)
    final_cap = len(B) * (r-r**2) / 2
    assert actual_excess <= first_cap <= second_cap <= final_cap
    assert retained_mean - edge_mean <= anchor_mean
    assert len(B)*(r+r**2)/2 - len(edges)*r**2 <= anchor_mean
    counts['strict_heterogeneous_products'] += len(set(h.values())) > 1
    counts['positive_excess_reaches_final_cap'] += (actual_excess == final_cap and final_cap > 0)
    counts['exact_two_stage_laws'] += 1


def examine(n, edge_list, counts):
    V = frozenset(range(n))
    neighbors = {v: frozenset(u for u in V if (min(u,v),max(u,v)) in edge_list) for v in V}
    if any(len(neighbors[u] & neighbors[v]) > 1 for u,v in combinations(V,2)):
        return False
    independent = [S for S in subsets(V) if all(not (neighbors[v]&S) for v in S)]
    alpha = max(map(len,independent))
    counts['c4free_graph_inputs'] += 1
    for I in (s for s in independent if len(s)==alpha):
        counts['maximum_sets'] += 1
        for B in subsets(V-I):
            if not B:
                continue
            counts['outside_families'] += 1
            profiles = [dict(zip(sorted(I),(F(1,2),)*len(I))),
                        {v:(F(1,3),F(2,3),F(1),F(3,5))[i%4] for i,v in enumerate(sorted(I))}]
            for t in profiles:
                hmin=min(prod((t[v] for v in I&neighbors[b]), start=F(1)) for b in B)
                for r in (hmin, hmin/2):
                    check_law(I,B,neighbors,t,r,counts)
            for J in subsets(I):
                Z=I-J
                sizes={len(neighbors[b]&Z) for b in B}
                D=max(sizes)
                if D==0:
                    continue
                # A whole layer 0..D, including roots with no Z neighbors.
                t={v:F(1,2) if v in Z else F(1) for v in I}
                check_law(I,B,neighbors,t,F(1,2)**D,counts)
                # Integer equivalent of the advertised root-power consequence.
                assert len(B)<=(32*len(J))**2 or len(B)**(D+1)<=(32*len(Z))**(2*D)
                counts['partition_specializations'] += 1
                counts['varying_zero_support_specializations'] += len(sizes)>1
    return True


def main():
    counts=Counter()
    exhaustive={}
    for n in range(1,5):
        exhaustive[n]=sum(examine(n,E,counts) for E in subsets(combinations(range(n),2)))
    # Triangle i,b,c with different extra support roots for b,c.
    targeted=[(5,[(0,3),(0,4),(3,4),(1,3),(2,4)]),
              (7,[(0,3),(0,4),(1,4),(1,5),(2,5),(2,6),(3,6)]),
              (7,[(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)])]
    for n,E in targeted:
        assert examine(n,frozenset(E),counts)
    for key in ['strictly_positive_excess_marginals','strict_heterogeneous_products',
                'positive_excess_reaches_final_cap','varying_zero_support_specializations']:
        assert counts[key]>0
    print(json.dumps({'status':'PASS','exhaustive_labeled_c4free_by_order':exhaustive,
                      'specified_graphs':targeted,'counts':dict(sorted(counts.items())),
                      'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'python':platform.python_version(),'arithmetic':'fractions.Fraction',
                      'scope':'Finite exact probability laws and endpoint-deletion exchanges. '
                              'General power conclusion proved separately by hand.'},indent=2))


if __name__=='__main__':
    main()
