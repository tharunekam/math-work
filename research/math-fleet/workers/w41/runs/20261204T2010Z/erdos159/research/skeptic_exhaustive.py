#!/usr/bin/env python3
"""Exact finite checks of independent-set exchange lemmas in C4-free graphs.

Uses only the Python standard library.  Graphs are labelled by 0,...,n-1 and
represented by integer adjacency bitsets.  No asymptotic conclusion is inferred.
"""

import argparse
import itertools
import json
import time
from collections import defaultdict
from pathlib import Path


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def edges(adj):
    return [(u, v) for u in range(len(adj)) for v in bits(adj[u]) if u < v]


def c4_free(adj):
    return all((adj[u] & adj[v]).bit_count() <= 1
               for u in range(len(adj)) for v in range(u))


def triangle_free(adj):
    return all(not (adj[u] & adj[v]) for u, v in edges(adj))


def independent(adj, mask):
    return all(not (adj[v] & mask) for v in bits(mask))


def maximum_independent_sets(adj):
    n = len(adj)
    valid = [False] * (1 << n)
    valid[0] = True
    maximum, winners = 0, [0]
    for mask in range(1, 1 << n):
        bit = mask & -mask
        v = bit.bit_length() - 1
        tail = mask ^ bit
        if valid[tail] and not (adj[v] & tail):
            valid[mask] = True
            size = mask.bit_count()
            if size > maximum:
                maximum, winners = size, [mask]
            elif size == maximum:
                winners.append(mask)
    return maximum, winners


def exchange_data(adj, I):
    n, a = len(adj), I.bit_count()
    assert independent(adj, I)
    outside = ((1 << n) - 1) ^ I
    private = {v: 0 for v in bits(I)}
    traces, multi = {}, []
    for x in bits(outside):
        trace = adj[x] & I
        assert trace, "maximum independent sets are dominating"
        traces[x] = trace
        if trace.bit_count() == 1:
            private[next(bits(trace))] |= 1 << x
        else:
            multi.append(x)

    for v, P in private.items():
        assert P.bit_count() <= 2
        for x in bits(P):
            assert (adj[x] & P) == (P ^ (1 << x)), "private fibre must be a clique"

    pair_budget = sum(t.bit_count() * (t.bit_count() - 1) // 2 for t in traces.values())
    assert pair_budget <= a * (a - 1) // 2
    assert n <= 3 * a + a * (a - 1) // 2

    # Root's additional C4 coupling: supports of H-neighbours of a fixed
    # outside vertex are disjoint subsets of I.  This does not require I to
    # be maximum, although this exhaustive caller supplies a maximum I.
    for v in bits(outside):
        seen_support = 0
        for w in bits(adj[v] & outside):
            assert not (seen_support & traces[w])
            seen_support |= traces[w]
        assert sum(traces[w].bit_count() for w in bits(adj[v] & outside)) <= a
    weighted_coupling = sum(traces[w].bit_count() * (adj[w] & outside).bit_count()
                            for w in bits(outside))
    assert weighted_coupling <= a * outside.bit_count()

    positive = {v: P for v, P in private.items() if P}
    J = sum(1 << v for v in positive)
    Z = I ^ J
    reps = {v: next(bits(P)) for v, P in positive.items()}
    R = sum(1 << x for x in reps.values())
    e_R = sum((adj[x] & R).bit_count() for x in bits(R)) // 2
    singles = sum(P.bit_count() == 1 for P in private.values())
    paired = sum(P.bit_count() == 2 for P in private.values())
    Q_J = [x for x in multi if not (traces[x] & Z)]
    vertex_charges, edge_charges = {}, {}

    for x in Q_J:
        S = list(bits(traces[x]))
        near_reps = [v for v in S if adj[x] & (1 << reps[v])]
        if near_reps:
            v = near_reps[0]
            assert private[v].bit_count() == 1, "paired private fibres forbid this adjacency"
            assert v not in vertex_charges, "two charges would give a C4 through v and p_v"
            vertex_charges[v] = x
        else:
            choices = [(u, v) for u in S for v in S
                       if u < v and adj[reps[u]] & (1 << reps[v])]
            assert choices, "otherwise replace S by its representatives and x"
            u, v = choices[0]
            charge = tuple(sorted((reps[u], reps[v])))
            assert charge not in edge_charges, "two traces sharing u,v would give a C4"
            edge_charges[charge] = x

    assert len(vertex_charges) <= singles
    assert len(edge_charges) <= e_R
    assert len(Q_J) <= singles + e_R
    sum_degree_Z = sum(adj[v].bit_count() for v in bits(Z))
    assert n <= a + 2 * len(positive) + e_R + sum_degree_Z
    assert all(adj[v].bit_count() <= 2 * a for v in range(n))

    q21 = []
    for x in multi:
        S = list(bits(traces[x]))
        if len(S) == 2:
            counts = [private[v].bit_count() for v in S]
            assert counts != [2, 2], "a two-root exchange would augment I"
            if sorted(counts) == [1, 2]:
                v = S[counts.index(1)]
                p = next(bits(private[v]))
                assert adj[x] & (1 << p)
                q21.append((x, v))
        if len(S) <= 3 and all(private[v].bit_count() == 2 for v in S):
            raise AssertionError("up to three paired fibres admit an independent transversal")
    assert len({v for _, v in q21}) == len(q21)
    # The mixed 2/1 vertices already belong to Q_J.  Only the all-singleton
    # subfamily is disjoint from them, so adding all of Q_J would double count.
    Q_single = [x for x in Q_J
                if all(private[v].bit_count() == 1 for v in bits(traces[x]))]
    assert len(Q_single) + len(q21) <= e_R + singles

    tf = triangle_free(adj)
    if tf:
        assert paired == 0 and not vertex_charges
        assert n <= a + len(positive) + e_R + sum_degree_Z
        assert all(adj[v].bit_count() <= a for v in range(n))
    return {"alpha": a, "private_singletons": singles, "private_pairs": paired,
            "zero_private": Z.bit_count(), "representative_edges": e_R,
            "multi_supported_on_positive": len(Q_J), "pair_budget": pair_budget,
            "weighted_coupling": weighted_coupling,
            "weighted_coupling_bound": a * outside.bit_count(), "triangle_free": tf}


def extensions(adj):
    """Every C4-free one-vertex extension, with no duplicates.

    New neighbours u,v must have no old common neighbour.  This is exactly the
    condition excluding a four-cycle containing the new vertex.
    """
    n = len(adj)
    conflict = [0] * n
    for u in range(n):
        for v in range(u):
            if adj[u] & adj[v]:
                conflict[u] |= 1 << v
                conflict[v] |= 1 << u
    allowed = [False] * (1 << n)
    allowed[0] = True
    for S in range(1 << n):
        if S:
            bit = S & -S
            u = bit.bit_length() - 1
            tail = S ^ bit
            allowed[S] = allowed[tail] and not (conflict[u] & tail)
        if allowed[S]:
            yield tuple(adj[u] | ((1 << n) if S & (1 << u) else 0)
                        for u in range(n)) + (S,)


def exhaustive(max_n):
    stats = defaultdict(lambda: {"graphs": 0, "maximum_independent_sets": 0,
                                 "all_private_maximum_sets": 0,
                                 "zero_private_maximum_sets": 0})
    def visit(adj):
        n = len(adj)
        if n:
            a, winners = maximum_independent_sets(adj)
            stats[n]["graphs"] += 1
            stats[n]["maximum_independent_sets"] += len(winners)
            for I in winners:
                data = exchange_data(adj, I)
                stats[n]["all_private_maximum_sets"] += data["zero_private"] == 0
                stats[n]["zero_private_maximum_sets"] += data["zero_private"] == a
        if n < max_n:
            for child in extensions(adj):
                visit(child)
    visit(())
    return dict(stats)


def paired_transversal_check(max_groups=4):
    """Exhaust all cross-edge patterns among up to four private pairs.

    Between two pairs at most one cross-edge is possible: two sharing an
    endpoint give a common neighbour of a matched pair; two disjoint edges
    give a C4 using the two pair edges.  Thus there are five choices per pair.
    """
    answer = []
    for k in range(1, max_groups + 1):
        pairs = list(itertools.combinations(range(k), 2))
        candidates = accepted = unsat = 0
        first = None
        for choices in itertools.product(range(5), repeat=len(pairs)):
            candidates += 1
            es = [(2 * i, 2 * i + 1) for i in range(k)]
            for (i, j), choice in zip(pairs, choices):
                if choice:
                    code = choice - 1
                    es.append((2 * i + (code // 2), 2 * j + (code % 2)))
            adj = graph(2 * k, es)
            if not c4_free(adj) or any(adj[2*i] & adj[2*i+1] for i in range(k)):
                continue
            accepted += 1
            if not any(independent(adj, sum(1 << (2*i + ((mask >> i) & 1))
                                               for i in range(k)))
                       for mask in range(1 << k)):
                unsat += 1
                first = first or es
        answer.append({"groups": k, "candidate_patterns": candidates,
                       "admissible_patterns": accepted,
                       "without_independent_transversal": unsat,
                       "first_obstruction": first})
    return answer


def examples():
    star = graph(4, [(0, 1), (0, 2), (0, 3)])
    # Kneser KG(5,2), ordered so that (2i,2i+1) are disjoint pairs and form
    # a perfect matching.  The hand proof in skeptic.md uses these labels.
    petersen_labels = [(1,2), (3,4), (1,3), (2,5), (1,4),
                       (3,5), (1,5), (2,4), (2,3), (4,5)]
    petersen_edges = [(u, v) for u in range(10) for v in range(u+1, 10)
                      if set(petersen_labels[u]).isdisjoint(petersen_labels[v])]
    pet = graph(10, petersen_edges)
    pa, psets = maximum_independent_sets(pet)
    pdata = [exchange_data(pet, I) for I in psets]
    # Five root vertices, each with a private pair.  The private vertices
    # induce Petersen; a final vertex is adjacent to all five roots.
    lifted_edges = [(u+5, v+5) for u, v in petersen_edges]
    lifted_edges += [(i, 5+2*i+j) for i in range(5) for j in range(2)]
    lifted_edges += [(15, i) for i in range(5)]
    lifted = graph(16, lifted_edges)
    la, _ = maximum_independent_sets(lifted)
    assert c4_free(lifted) and la == 5
    lifted_data = exchange_data(lifted, (1 << 5) - 1)
    cycle5 = graph(5, [(i, (i+1) % 5) for i in range(5)])
    ca, csets = maximum_independent_sets(cycle5)
    return {
        "maximal_is_not_maximum": {
            "graph": "K1,3", "edges": edges(star), "I": [0],
            "I_is_maximal": True, "I_is_maximum": False,
            "private_fibre": [1, 2, 3], "private_fibre_is_clique": False,
            "baseline_with_this_I_fails": len(star) > 3},
        "petersen_zero_private_obstruction": {
            "vertices": 10, "edges": edges(pet), "labels": petersen_labels, "alpha": pa,
            "maximum_sets": [list(bits(I)) for I in psets],
            "all_maximum_sets_have_no_external_private_neighbour":
                all(d["zero_private"] == pa for d in pdata),
            "all_outside_traces_have_size_two": all(
                (pet[x] & I).bit_count() == 2
                for I in psets for x in range(10) if not (I >> x) & 1)},
        "five_pair_transversal_obstruction": {
            "vertices": 16, "edges": edges(lifted), "alpha": la,
            "maximum_I": list(range(5)), "extra_vertex": 15,
            "extra_vertex_I_trace": list(range(5)), "data": lifted_data,
            "private_graph_independence": pa,
            "purpose": "Refutes the inference that all nonempty private fibres provide a simultaneous independent transversal."},
        "triangle_free_exchange_count_equality": {
            "graph": "C5", "alpha": ca,
            "I": list(bits(csets[0])), "data": exchange_data(cycle5, csets[0]),
            "identity": "N = 2 alpha + e(representatives) = 5"}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    assert 1 <= args.max_n <= 8
    started = time.monotonic()
    result = {"status": "PASS", "method": "exhaustive labelled C4-free vertex extensions",
              "max_n": args.max_n, "statistics": exhaustive(args.max_n),
              "paired_transversal_patterns": paired_transversal_check(),
              "counterexamples_and_equalities": examples(),
              "scope": "Finite supporting-lemma checks only; no Lean execution or proof of Erdos159."}
    result["elapsed_seconds"] = time.monotonic() - started
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "statistics": result["statistics"],
                      "paired_transversal_patterns": result["paired_transversal_patterns"],
                      "elapsed_seconds": result["elapsed_seconds"]}, indent=2))


if __name__ == "__main__":
    main()
