"""Generate the five-vertex normalizers and the two-stage enumeration receipt."""
import argparse
from itertools import combinations, permutations
import json

from permutation_cover import find_cover
from six_vertex import TRIPLES, admissible


def pull(mask, indices):
    """Bit j in the result is bit indices[j] in the given mask."""
    return sum(((mask >> source) & 1) << j for j, source in enumerate(indices))


def induced_indices(order, triples):
    index = {edge: i for i, edge in enumerate(triples)}
    return [index[tuple(sorted(order[v] for v in edge))] for edge in triples]


def passes_four(mask, quadruples):
    return all(sum((mask >> j) & 1 for j in q) in (1, 2, 4) for q in quadruples)


def high_cover():
    vertices = range(1, 6)
    triples = list(combinations(vertices, 3))
    quads = [[triples.index(t) for t in combinations(q, 3)] for q in combinations(vertices, 4)]
    allowed = [q for q in range(1024) if passes_four(q, quads)]
    # Retain lexicographic permutation order as a deterministic tie breaker.
    moves = {}
    for tail in permutations(vertices):
        order = (0, *tail)
        bits = induced_indices(order, triples)
        moves[order] = {m for m in allowed if pull(m, bits) < m}
    remaining = set.union(*moves.values())
    minima = sorted(set(allowed) - remaining)
    rows = []
    while remaining:
        order = max(moves, key=lambda p: len(moves[p] & remaining))
        bits = induced_indices(order, TRIPLES)
        high = induced_indices(order, triples)
        assert bits[10:] == [10+i for i in high]
        rows.append(dict(p=order, low=bits[:10], high=high))
        remaining.difference_update(moves[order])
    return dict(minima=minima, quadruples=quads, moves=rows)


def replay(high):
    cover = find_cover()
    all_bits = []
    for row in cover["cover"]:
        p = row["permutation"]
        inverse = [p.index(i) for i in range(6)]
        all_bits.append(induced_indices(inverse, TRIPLES))
    admissible_high = [q for q in range(1024) if passes_four(q, high["quadruples"])]
    actual_high = [q for q in admissible_high if
                   all(q <= pull(q, move["high"]) for move in high["moves"])]
    assert actual_high == high["minima"]
    minima = set()
    counts = {}
    total = 0
    for q in actual_high:
        count = 0
        for low in range(1024):
            m = q*1024 + low
            if admissible(m):
                total += 1
                if all(m <= pull(m, bits) for bits in all_bits):
                    minima.add(m)
                    count += 1
        counts[q] = count
    assert sorted(minima) == cover["minima"]
    return dict(coarse_tested=1024, admissible_five_vertex_masks=len(admissible_high),
                normalized_five_vertex_masks=actual_high, coarse_vertex_relabelings=len(high["moves"]),
                fine_tested=1024*len(actual_high), admissible_normalized_extensions=total,
                least_extensions_by_high_mask=counts, least_extensions=sorted(minima))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("result", choices=("high-cover", "receipt"))
    response = parser.parse_args().result
    high = high_cover()
    print(json.dumps(high if response == "high-cover" else replay(high), indent=2))
