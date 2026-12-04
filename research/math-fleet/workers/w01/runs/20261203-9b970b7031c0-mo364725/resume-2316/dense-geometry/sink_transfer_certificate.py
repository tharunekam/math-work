"""Check the signed exchange identities at a rootless directed sink."""
from collections import Counter
from itertools import combinations, product
import json

from locked_tetra_certificate import colors, FACES


def classify(edge):
    faces = []
    for order, face in enumerate(FACES):
        terms = [(k, (-1)**j * edge[k]) for j, k in enumerate(face) if edge[k]]
        multiplicities = Counter(abs(x) for k, x in terms)
        if len(terms) == 1 or len(multiplicities) > 2:
            return
        if len(terms) == 2 and len(multiplicities) > 1:
            return
        if not terms:
            continue
        target = multiplicities.most_common(1)[0][0]
        repeated = tuple(k for k, x in terms if abs(x) == target)
        gain = sum(x // target for k, x in terms if abs(x) == target)
        others = [(k, x) for k, x in terms if abs(x) != target]
        single = others[0][0] if others else None
        source = abs(others[0][1]) if others else target
        faces.append((len(terms), source, target, single, repeated, gain, (-1)**order))
    return faces


def check(edge, faces, sink, incoming_locked, counts):
    parent = list(range(6))

    def root(k):
        while parent[k] != k:
            k = parent[k]
        return k

    ordinary = []
    for size, source, target, single, repeated, gain, sign in faces:
        if size == 2:
            ordinary.append((*repeated, bool(gain)))
            continue
        if source in sink and target not in sink:
            return
        if source in sink or incoming_locked and target in sink:
            if abs(gain) != len(repeated):
                return
            for k in repeated[1:]:
                parent[root(k)] = root(repeated[0])

    if any(bad and root(a) == root(b) for a,b,bad in ordinary):
        return
    for (a,b,bad),(c,d,bad2) in combinations(ordinary,2):
        if (bad or bad2) and root(a) != root(b) and {root(a),root(b)} == {root(c),root(d)}:
            return

    counts['passing'] += 1
    for i in sink:
        mixed = [f for f in faces if f[0] == 3 and f[1] != f[2] and f[2] == i]
        inside = [f for f in mixed if f[1] in sink]
        outside = [f for f in mixed if f[1] not in sink]
        internal_sum = sum(f[5]*f[6]//2 for f in inside)
        external_sum = sum(f[5]*f[6]//2 for f in outside)
        if incoming_locked:
            assert internal_sum + external_sum == 0
        if not internal_sum:
            continue
        counts['nonzero_internal_target_sums'] += 1
        assert abs(internal_sum) == 2 and external_sum == -internal_sum
        assert len(inside) == len(outside) == 2 and all(abs(f[5]) == 2 for f in mixed)
        assert inside[0][3] == inside[1][3] and outside[0][3] == outside[1][3]
        # The two source edges are opposite, the other four carry the target.
        p, q = inside[0][3], outside[0][3]
        assert p != q and not any(p in face and q in face for face in FACES)
        assert all(abs(x) == i for k,x in enumerate(edge) if k not in (p,q))


def run():
    counts = [Counter(), Counter()]
    for pattern in colors():
        for signs in product((-1,1), repeat=sum(bool(x) for x in pattern)):
            it = iter(signs)
            edge = tuple(x*next(it) if x else 0 for x in pattern)
            faces = classify(edge)
            if faces is None:
                continue
            for mark in range(1, 1 << max(pattern)):
                sink = {j+1 for j in range(max(pattern)) if mark & (1 << j)}
                for incoming_locked in (False,True):
                    check(edge, faces, sink, incoming_locked, counts[incoming_locked])
    return dict(ordinary_sink=dict(counts[0]), all_incoming_locked=dict(counts[1]),
                opposite_source_exchange_verified=True, all_locked_target_sum_zero=True)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
