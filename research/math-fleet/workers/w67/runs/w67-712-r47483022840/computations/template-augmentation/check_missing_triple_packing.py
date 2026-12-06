"""Check the constructive arc packing against every repeated-colour quartet."""

from functools import cache
from itertools import combinations, combinations_with_replacement
import json
import random


def check_order(n, samples, seed):
    vertices = tuple(range(n))
    triples = list(combinations(vertices, 3))
    bit = {triple: 1 << i for i, triple in enumerate(triples)}
    tetrahedra = [sum(bit[t] for t in combinations(q, 3)) for q in combinations(vertices, 4)]

    def pack(H, subset):
        a, b, c = next(t for t in combinations(subset, 3) if not H & bit[t])
        D = tuple(v for v in subset if v not in (a, b, c))
        arcs = pack(H, D) if len(D) >= 4 else {(v, a) for v in D}
        return arcs | {(a, b), (a, c), (b, c), (c, D[0])}

    @cache
    def obstruction_masks(arcs):
        assert len(arcs) >= n + (n - 1) // 3
        assert all((j, i) not in arcs for i, j in arcs)
        masks = set()
        for quartet in combinations_with_replacement(vertices, 4):
            if len(set(quartet)) == 4:
                continue
            required = 0
            for face in combinations(quartet, 3):
                a, b, c = face
                if a < b < c:
                    required |= bit[face]
                elif a == b == c:
                    break
                else:
                    repeated_pair = (a, c) if a == b else (c, a)
                    if repeated_pair not in arcs:
                        break
            else:
                masks.add(required)
        return masks

    witness_count = 0
    minimum = None
    rng = random.Random(seed)
    if samples is None:
        families = range(1 << len(triples))
    else:
        def random_families():
            containing = {t: [s for s in tetrahedra if s & t] for t in bit.values()}
            for _ in range(samples):
                candidates = list(bit.values())
                rng.shuffle(candidates)
                H = 0
                for t in candidates:
                    trial = H | t
                    if all(trial & q != q for q in containing[t]):
                        H = trial
                yield H
        families = random_families()
    for H in families:
        if any(H & q == q for q in tetrahedra):
            continue
        arcs = frozenset(pack(H, vertices))
        assert all(H & req != req for req in obstruction_masks(arcs))
        assert 6 * H.bit_count() + 3 * len(arcs) <= n**3
        minimum = len(arcs) if minimum is None else min(minimum, len(arcs))
        witness_count += 1
    return {"order": n, "mode": "exhaustive" if samples is None else "maximal samples",
            "families": witness_count, "minimum_observed_arcs": minimum,
            "guaranteed_arcs": n + (n - 1) // 3}


if __name__ == "__main__":
    print(json.dumps({"seed": 712, "checks": [
        check_order(n, None if n <= 6 else 25, 712 + n)
        for n in (*range(4, 14), 16, 19)
    ]}, indent=2))
