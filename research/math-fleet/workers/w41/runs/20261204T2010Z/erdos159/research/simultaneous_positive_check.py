#!/usr/bin/env python3
"""Exact bounded check of simultaneous positive-root exchanges (P1)--(P3)."""
import itertools
import json
import random
from collections import Counter

import lex_private_check as lex

base = lex.base


def check_graph(adj, counts, examples):
    assert base.c4_free(adj)
    _, winners = base.maximum_independent_sets(adj)
    profiles = {I: lex.profile(adj, I) for I in winners}
    rho = max(p['score'][0] for p in profiles.values())
    triangle_free = base.triangle_free(adj)
    counts['graphs'] += 1
    for I, prof in profiles.items():
        if prof['score'][0] != rho:
            continue
        J, Z = prof['positive'], prof['zero']
        roots = list(base.bits(J))
        counts['primary_optima'] += 1
        for choices in itertools.product(*(base.bits(prof['private'][v]) for v in roots)):
            rep = dict(zip(roots, choices))
            all_reps = sum(1 << x for x in choices)
            isolates = sum(1 << v for v in roots if not adj[rep[v]] & all_reps)
            charged = set()
            for q, support in prof['supports'].items():
                U = support & J
                if (support & Z).bit_count() != 1 or not U or U & ~isolates:
                    continue
                near = [v for v in base.bits(U) if adj[q] & (1 << rep[v])]
                assert near
                v = near[0]
                assert prof['private'][v] == (1 << rep[v]) and v not in charged
                charged.add(v)
                counts['isolated_support_near_charges'] += 1
            T = J
            while T:
                R = sum(1 << rep[v] for v in base.bits(T))
                if base.independent(adj, R):
                    new = profiles[(I & ~T) | R]
                    assert R & ~new['positive'] == 0
                    for v in base.bits(T):
                        assert new['private'][rep[v]] & (1 << v)
                    Q = {q for q, S in prof['supports'].items()
                         if (S & Z).bit_count() == 1 and S & J and not S & J & ~T
                         and not adj[q] & R}
                    gained = 0
                    for z in base.bits(Z):
                        f = sum(1 << q for q in Q if adj[q] & (1 << z))
                        assert f == new['private'][z]
                        if f:
                            gained |= 1 << z
                    lost = J & ~T & ~new['positive']
                    boundary = sum(1 << v for v in base.bits(J & ~T) if adj[rep[v]] & R)
                    assert new['score'][0] - rho == gained.bit_count() - lost.bit_count()
                    assert not lost & ~boundary and gained.bit_count() <= lost.bit_count()
                    assert len(Q) <= (1 if triangle_free else 2) * lost.bit_count()
                    counts['independent_nonempty_swap_sets'] += 1
                    counts['multi_root_swaps'] += (T.bit_count() >= 2)
                    counts['eligible_occurrences'] += len(Q)
                    for q in Q:
                        if (adj[q] & J).bit_count() >= 2:
                            counts['eligible_high_support_occurrences'] += 1
                            if not examples:
                                examples.append(dict(edges=base.edges(adj), n=len(adj),
                                    I=list(base.bits(I)), T=list(base.bits(T)), reps=rep,
                                    q=q, old_support=list(base.bits(adj[q] & I)),
                                    gained=list(base.bits(gained)), lost=list(base.bits(lost))))
                T = (T - 1) & J
            counts['representative_selections'] += 1


def main():
    exhaustive, sampled, examples = Counter(), Counter(), []
    def visit(adj):
        if adj:
            check_graph(adj, exhaustive, examples)
        if len(adj) < 6:
            for child in base.extensions(adj):
                visit(child)
    visit(())
    seed = 15941204
    rng = random.Random(seed)
    for i in range(400):
        n = 8 + i % 9
        check_graph(lex.sampled_graph(n, rng, 0.14 + 0.045 * (i % 5)), sampled, examples)
    print(json.dumps(dict(status='PASS', scope='finite checks only', exhaustive_orders=[1,6],
        exhaustive=dict(exhaustive), seed=seed, sampled_orders=[8,16], samples=400,
        sampled=dict(sampled), high_support_example=examples, lean_execution=False,
        official_checker_execution=False, root_proved=False), sort_keys=True))


if __name__ == '__main__':
    main()
