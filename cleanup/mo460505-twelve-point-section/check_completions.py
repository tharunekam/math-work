"""Check the two-vertex completions of punctured marked one-factorizations."""
import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

CATALOGUE_BLOB = "5ba78e042242b3eb37dd882834e214172cfd4561"


def edge(a, b):
    return tuple(sorted((a, b)))


def compare_factorization(factors, vertices):
    pairs = []
    for factor in factors:
        endpoints = [x for pair in factor for x in pair]
        assert sorted(endpoints) == sorted(vertices)
        pairs.extend(factor)
    assert sorted(pairs) == list(itertools.combinations(sorted(vertices), 2))


def lifts(factors, holes):
    survivors = set(range(14)).difference(holes)
    adjacency = {}
    retained = []
    special = []
    for color, factor in enumerate(factors):
        retained.append([p for p in factor if set(p) <= survivors])
        lone = sorted(survivors.difference(x for p in retained[-1] for x in p))
        if not lone:
            special.append(color)
            continue
        assert len(lone) == 2
        for x in lone:
            adjacency.setdefault((0, color), []).append((1, x))
            adjacency.setdefault((1, x), []).append((0, color))
    assert len(special) == 1
    assert len(adjacency) == 24 and all(len(v) == 2 for v in adjacency.values())
    unseen = set(adjacency)
    cycles = []
    while unseen:
        start = min(unseen)
        path = [start]
        previous, point = None, start
        while True:
            following = next(v for v in sorted(adjacency[point]) if v != previous)
            if following == start:
                break
            assert following not in path
            path.append(following)
            previous, point = point, following
        assert len(path) >= 4 and len(path) % 2 == 0
        unseen.difference_update(path)
        cycles.append(path)
    completions = set()
    for choices in itertools.product((0, 1), repeat=len(cycles)):
        fresh = [list(f) for f in retained]
        fresh[special[0]].append(holes)
        for cycle, choice in zip(cycles, choices):
            for i, (a, b) in enumerate(zip(cycle, cycle[1:] + cycle[:1])):
                color, vertex = sorted((a, b))
                fresh[color[1]].append(edge(vertex[1], holes[(i+choice) % 2]))
        compare_factorization(fresh, range(14))
        completions.add(tuple(tuple(sorted(f)) for f in fresh))
    assert len(completions) == 2 ** len(cycles)
    original = tuple(tuple(sorted(f)) for f in factors)
    assert original in completions
    return tuple(sorted(len(c) for c in cycles))


def check_incidence_counts():
    # t = secant triples, d = marked-order-two blocks, e = special empty
    # fiber through y, q = special triple fiber through y.
    for kind in ("empty", "triple"):
        options = {}
        for marked in (0, 1):
            allowed = set()
            for t in range(1, 5):
                for d in range(14):
                    for pairs in range(14):
                        e = marked if kind == "empty" else 0
                        q = marked if kind == "triple" else 0
                        if e + d + pairs + q != 13 - 3*t:
                            continue
                        if d + 2*pairs + 3*q == 12:
                            allowed.add((t, d))
            options[marked] = allowed
        assert options[0] == {(1, 8), (2, 2)}
        if kind == "empty":
            assert options[1] == {(1, 6), (2, 0)}
        else:
            assert options[1] == {(1, 9), (2, 3)}
        exceptional, ordinary = 4, 37
        assert exceptional + ordinary == 41 and exceptional + 2*ordinary == 78
        possible = []
        for x in range(5 if kind == "empty" else 3):
            d_total = 32 - 2*x if kind == "empty" else 32 + x
            double_blocks = 24 if kind == "empty" else 27
            if d_total <= double_blocks + 6 - x*(x-1)//2:
                possible.append(x)
        assert possible == ([1, 2, 3, 4] if kind == "empty" else [0, 1])
        print(kind, "possible exceptional occupancies by the pair bound", *possible)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    data = parser.parse_args().catalogue.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert blob == CATALOGUE_BLOB
    check_incidence_counts()
    entries = json.loads(data)
    profiles = Counter()
    rooted = Counter()
    for entry in entries:
        factors = [[edge(a,b) for a,b in f] for f in entry["factors"]]
        compare_factorization(factors, range(14))
        for holes in itertools.combinations(range(14), 2):
            cycles = lifts(factors, holes)
            profiles[cycles] += 1
            rooted[2**(len(cycles)-1)] += 1
    assert len(entries) == 14 and sum(profiles.values()) == 1274
    print(f"{len(entries)} factorizations, {sum(profiles.values())} deleted pairs")
    for profile, count in sorted(profiles.items()):
        print("cycle lengths", "+".join(map(str, profile)), count)
    for number, count in sorted(rooted.items()):
        print("completions up to exchanging the two new vertices", number, count)


if __name__ == "__main__":
    main()
