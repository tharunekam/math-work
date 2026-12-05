"""Check the bounded-lifts argument on all indicated finite graphs and a Sidon instance."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations


def conflicts(values):
    pairs = list(combinations_with_replacement(values, 2))
    return len({a + b for a, b in pairs}) < len(pairs)


def conditional_omission(length, past, unresolved):
    if past is None:
        raise ValueError("Missing earlier-neighbor count")
    kept = min(unresolved + 1, max(0, length - past))
    return 1 - Fraction(kept, unresolved + 1)


def choose_order(graph, lengths, weights):
    """Minimize an upper bound on weighted omitted vertices by conditional expectation."""
    pending = set(graph)
    earlier = dict.fromkeys(graph, 0)
    retained = []
    initial = sum(
        weights[v] * conditional_omission(lengths[v], 0, len(graph[v]))
        for v in graph
    )
    actual = 0
    while pending:
        deltas = {}
        if_next = {}
        for v in pending:
            count = len(graph[v] & pending)
            now = conditional_omission(lengths[v], earlier[v], count)
            if_next[v] = weights[v] * (int(earlier[v] >= lengths[v]) - now)
            if count:
                new = conditional_omission(lengths[v], earlier[v] + 1, count - 1)
                deltas[v] = weights[v] * (new - now)
        def change(v):
            return if_next[v] + sum(deltas[w] for w in graph[v] & pending)
        selected = min(pending, key=lambda v: (change(v), v))
        assert change(selected) <= 0
        if earlier[selected] < lengths[selected]:
            retained.append(selected)
        else:
            actual += weights[selected]
        pending.remove(selected)
        for w in graph[selected] & pending:
            earlier[w] += 1
    assert actual <= initial
    return initial, retained


def extend(fixed, prefix, modulus, lists):
    span = max(fixed)
    assert modulus > 2 * span
    assert not conflicts(fixed)
    assert not conflicts([2*x for x in fixed] + [2*x+1 for x in prefix])
    residues = [x % modulus for x in prefix] + list(lists)
    mod_sums = [(a+b) % modulus for a,b in combinations_with_replacement(residues, 2)]
    assert len(set(mod_sums)) == len(mod_sums)
    fixed_sums = {a+b for a,b in combinations_with_replacement(fixed, 2)}
    for b, pool in lists.items():
        assert len(set(pool)) == len(pool)
        assert all(x % modulus == b and x > span for x in pool)
        assert all(x > y + span and x + y + 1 not in fixed_sums for x in pool for y in prefix)
    differences = {b-a for a,b in combinations(sorted(fixed), 2)}
    signed = {d % modulus for k in differences for d in (k,-k)}
    graph = {b:set() for b in lists}
    for b,c in combinations(lists, 2):
        if (b-c) % modulus in signed:
            graph[b].add(c)
            graph[c].add(b)
    edge_count = sum(map(len,graph.values()))//2
    assert edge_count <= len(differences)
    lengths = {b:len(v) for b,v in lists.items()}
    bound, retained = choose_order(graph, lengths, dict.fromkeys(graph, 1))
    assigned = {}
    for b in retained:
        assigned[b] = next(x for x in lists[b] if all(abs(x-y) not in differences for y in assigned.values()))
    row = sorted([2*x for x in fixed] + [2*x+1 for x in prefix+list(assigned.values())])
    assert not conflicts(row)
    return edge_count,bound,row


def run():
    # Every labelled graph on four vertices and every retention threshold from 1 to 4.
    edges = list(combinations(range(4),2))
    examined = 0
    for mask in range(1<<len(edges)):
        graph = {i:set() for i in range(4)}
        for j,(a,b) in enumerate(edges):
            if mask & (1<<j):
                graph[a].add(b)
                graph[b].add(a)
        for length in range(1,5):
            omissions = []
            for order in permutations(range(4)):
                before = set()
                lost = 0
                for v in order:
                    lost += len(before & graph[v]) >= length
                    before.add(v)
                omissions.append(lost)
            expected, kept = choose_order(graph,dict.fromkeys(graph,length),dict.fromkeys(graph,1))
            assert expected == Fraction(sum(omissions),len(omissions))
            assert 4-len(kept) <= expected <= Fraction(mask.bit_count(),2*length-1)
            examined += 1
    # A Singer difference set mod 31; fix odd index zero and lift the others.
    fixed=[0,2,5,9]
    prefix=[0]
    residues=[1,3,8,12,18]
    modulus=31
    lists={b:[b+modulus,b+2*modulus] for b in residues}
    edges,bound,row=extend(fixed,prefix,modulus,lists)
    print(f"labelled graph/threshold pairs: {examined}")
    print(f"Sidon extension: {edges} edges, expected omissions {bound}, marks {row}")
    return row


if __name__ == "__main__":
    run()
