"""Verify maximum cardinality, short relations, and all in-range quartet exchanges."""

from itertools import combinations, combinations_with_replacement, product


def triple_unique(values, add_three=sum):
    triples = list(combinations_with_replacement(values, 3))
    return len({add_three(triple) for triple in triples}) == len(triples)


def formal_sum(triple):
    return tuple(map(sum, zip(*triple)))


def check_exchanges(values):
    basis = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    descriptors = [(i, j, k) for i, j in combinations_with_replacement(range(4), 2)
                   for k in range(4) if k not in (i, j)]
    assert len(descriptors) == 24
    formal, actual = {}, {}
    for site in descriptors:
        i, j, k = site
        value = values[i] + values[j] - values[k]
        if values[0] <= value <= values[-1]:
            formal[site] = tuple(x + y - z for x, y, z in zip(basis[i], basis[j], basis[k]))
            actual[site] = value
    assert len(set(actual.values())) == len(actual) == 7
    assert set(actual.values()).isdisjoint(values)
    generic = []
    for deleted in range(4):
        kept = [i for i in range(4) if i != deleted]
        for s, t in combinations(actual, 2):
            marks = [basis[i] for i in kept] + [formal[s], formal[t]]
            if triple_unique(marks, formal_sum):
                generic.append((deleted, s, t))
            assert not triple_unique([values[i] for i in kept] + [actual[s], actual[t]])
    assert generic == [(1, (1, 1, 0), (1, 3, 2)), (2, (0, 2, 1), (2, 2, 3)),
                       (2, (1, 2, 0), (2, 2, 3))]
    print(values, "in-range sites", list(actual.values()), "generic passes 3/84, actual 0/84")


def check_relations(values):
    relations = set()
    for b, c, d in product(range(-6, 7), repeat=3):
        v = (-b-c-d, b, c, d)
        if 0 < sum(map(abs, v)) <= 12 and sum(x*y for x, y in zip(v, values)) == 0:
            relations.add(v)
    assert relations == {(-2, 3, -2, 1), (2, -3, 2, -1)}


if __name__ == "__main__":
    candidates = [(0, *tail) for tail in combinations(range(1, 20), 4)]
    assert len(candidates) == 3876 and not any(map(triple_unique, candidates))
    print("Five-element B3 sets on [0,19] with minimum zero: 0/3876")
    for quartet in [(0, 1, 11, 19), (0, 1, 25, 47)]:
        assert triple_unique(quartet)
        check_relations(quartet)
        check_exchanges(quartet)
