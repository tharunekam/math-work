"""Exact orbit-subset search for four-petal-sunflower-free cyclic triple systems."""
from collections import Counter
from itertools import combinations
import argparse
import json
import math


def vertex_mask(vertices):
    return sum(1 << vertex for vertex in vertices)


def triple_orbits(v):
    seen = set()
    result = []
    for triple in combinations(range(v), 3):
        if triple in seen:
            continue
        orbit = {tuple(sorted((x+i) % v for x in triple)) for i in range(v)}
        seen.update(orbit)
        result.append((triple, tuple(sorted(map(vertex_mask, orbit)))))
    assert len(seen) == math.comb(v, 3)
    return result


def has_matching(edges, size):
    """Enumerate increasing index sequences, abandoning intersecting edges."""
    if size == 0:
        return True
    if len(edges) < size:
        return False
    if size == 1:
        return bool(edges)
    for i, edge in enumerate(edges[:len(edges)-size+1]):
        tail = [other for other in edges[i+1:] if not edge & other]
        if has_matching(tail, size-1):
            return True
    return False


def cyclic_has_sunflower(v, edges):
    # A nonempty core may be translated to contain vertex 0.
    at_zero = [edge ^ 1 for edge in edges if edge & 1]
    count = Counter()
    for pair in at_zero:
        count[pair & -pair] += 1
        count[pair ^ (pair & -pair)] += 1
    if max(count.values(), default=0) >= 4:
        return True
    if v >= 9 and has_matching(at_zero, 4):
        return True
    if v >= 12:
        # Every matching can be translated so one member contains vertex 0.
        for pair in at_zero:
            edge = pair | 1
            if has_matching([e for e in edges if not edge & e], 3):
                return True
    return False


def solve(v):
    orbits = triple_orbits(v)
    admissible = [(rep, edges) for rep, edges in orbits if not cyclic_has_sunflower(v, edges)]
    # A violating collection uses at most four orbits. Store the minimal
    # forbidden orbit-index subsets before enumerating independent sets.
    forbidden = []
    end_at = [[] for _ in admissible]
    for size in range(2, min(4, len(admissible))+1):
        for indices in combinations(range(len(admissible)), size):
            mask = vertex_mask(indices)
            if any(mask & forbidden_set == forbidden_set for forbidden_set in forbidden):
                continue
            edges = [e for index in indices for e in admissible[index][1]]
            if cyclic_has_sunflower(v, edges):
                forbidden.append(mask)
                end_at[indices[-1]].append(mask)
    best_size = -1
    best_mask = 0
    maximizers = 0
    size_counts = Counter()

    def enumerate_subsets(i, mask, size):
        nonlocal best_size, best_mask, maximizers
        if i == len(admissible):
            size_counts[size] += 1
            if size > best_size:
                best_size, best_mask, maximizers = size, mask, 1
            elif size == best_size:
                maximizers += 1
            return
        enumerate_subsets(i+1, mask, size)
        with_i = mask | (1 << i)
        if all(with_i & f != f for f in end_at[i]):
            enumerate_subsets(i+1, with_i, size + len(admissible[i][1]))

    enumerate_subsets(0, 0, 0)
    witness = [rep for i, (rep, _) in enumerate(admissible) if best_mask & (1 << i)]
    return {"v":v, "orbits":len(orbits), "admissible_single_orbits":len(admissible),
            "minimal_forbidden_orbit_set_counts":dict(sorted(Counter(f.bit_count() for f in forbidden).items())),
            "family_size_counts":dict(sorted(size_counts.items())), "maximum":best_size,
            "number_of_maximizers":maximizers, "witness_orbit_representatives":witness}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lo", type=int, default=3)
    parser.add_argument("--hi", type=int, default=26)
    args = parser.parse_args()
    for n in range(args.lo, args.hi+1):
        print(json.dumps(solve(n)), flush=True)
