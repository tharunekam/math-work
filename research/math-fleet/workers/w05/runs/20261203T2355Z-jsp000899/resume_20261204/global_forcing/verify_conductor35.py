"""Independent field table and certificate verifier, with generation for p=5."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys


def field_data(p):
    dimension, constant, shift, root_order = {5: (6, 2, 0, 14), 7: (4, 1, 5, 10)}[p]
    size = p**dimension
    place = [p**j for j in range(dimension)]
    digits = [tuple(a // power % p for power in place) for a in range(size)]
    log = {}
    v = digits[1]
    # Multiplication by t+shift modulo t^dimension+t+constant.
    for i in range(size - 1):
        a = sum(q * d for q, d in zip(place, v))
        assert a and a not in log
        log[a] = i
        new = [shift*v[j] + (v[j-1] if j else 0) for j in range(dimension)]
        new[0] -= constant*v[-1]
        new[1] -= v[-1]
        v = tuple(c % p for c in new)
    assert v == digits[1] and len(log) == size - 1
    q = p**(dimension // 2)
    allowed_exponent = (size - 1) // ((q - 1) * root_order)
    allowed = {a for a, index in log.items() if index % allowed_exponent == 0}
    subfield = {0} | {a for a, index in log.items() if index % (q + 1) == 0}
    assert len(allowed) == (q - 1) * root_order and len(subfield) == q

    def adjacent(a, b):
        diff = sum(power * ((x - y) % p) for power, x, y in zip(place, digits[a], digits[b]))
        return diff in allowed

    extensions = sorted(a for a in allowed if adjacent(a, 1))
    thirds = sorted(set(extensions) - subfield)
    neighbors = {a: set() for a in extensions}
    for a, b in combinations(extensions, 2):
        if adjacent(a, b):
            neighbors[a].add(b)
            neighbors[b].add(a)
    return q, extensions, thirds, neighbors


def partition(nodes, neighbors):
    colors = {}
    for _ in nodes:
        uncolored = [i for i in nodes if i not in colors]
        def key(i):
            forbidden = {colors[j] for j in neighbors[i] if j in colors}
            return len(forbidden), len(neighbors[i].intersection(nodes)), -i
        i = max(uncolored, key=key)
        forbidden = {colors[j] for j in neighbors[i] if j in colors}
        colors[i] = next(c for c in range(len(nodes)+1) if c not in forbidden)
    return [[i for i in sorted(nodes) if colors[i] == c]
            for c in range(max(colors.values(), default=-1) + 1)]


def main():
    p = int(sys.argv[1])
    q, extensions, thirds, neighbors = field_data(p)
    if len(sys.argv) == 3:
        data = json.loads(Path(sys.argv[2]).read_text())
        rows = data['certificates']
    else:
        rows = [dict(third=i, available=len(neighbors[i]),
                     independent_sets=partition(neighbors[i], neighbors)) for i in thirds]
    assert [r['third'] for r in rows] == thirds
    sizes = Counter()
    color_counts = Counter()
    for row in rows:
        i, groups = row['third'], row['independent_sets']
        assert sorted(item for group in groups for item in group) == sorted(neighbors[i])
        assert all(a not in neighbors[b] for group in groups for a,b in combinations(group,2))
        assert row['available'] == len(neighbors[i])
        sizes[len(neighbors[i])] += 1
        color_counts[len(groups)] += 1
    result = dict(p=p, residue_field_size=q*q, real_subfield_size=q,
                  pair_extensions=len(extensions), nonline_thirds=len(thirds),
                  available_histogram=dict(sorted(sizes.items())),
                  color_count_histogram=dict(sorted(color_counts.items())),
                  nonlinear_clique_bound=3 + max(color_counts))
    if len(sys.argv) == 2:
        result['certificates'] = rows
    print(json.dumps(result, separators=(',', ':')))


if __name__ == '__main__':
    main()
