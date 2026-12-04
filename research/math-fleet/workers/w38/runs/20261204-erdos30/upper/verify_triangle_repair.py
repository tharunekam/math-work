"""Check integer edge defects on complete graphs, modulo vertex potentials."""
from itertools import combinations, product
import json


def check(k):
    edges = list(combinations(range(k), 2))
    triangles = list(combinations(range(k), 3))
    free = [e for e in edges if e[0] != 0]
    zero = {e: 0 for e in edges}
    checks = sharp = 0
    for coeffs in product((-1, 0, 1), repeat=len(free)):
        d = zero | dict(zip(free, coeffs))
        defects = {(i, j, l): d[i, j] + d[j, l] - d[i, l] for i, j, l in triangles}
        bad = [t for t in triangles if defects[t]]
        energy = sum(v*v for v in defects.values())
        incidence = [0]*k
        for (i, j), x in d.items():
            incidence[i] -= x
            incidence[j] += x
        assert energy == k*sum(x*x for x in d.values()) - sum(x*x for x in incidence)
        assert not bad or len(bad) >= k-2
        if bad and len(bad) == k-2:
            sharp += 1
            common = set.intersection(*(set(t) for t in bad))
            assert len(common) >= 2
            a, b = sorted(common)[:2]
            t = next(t for t in bad if a in t and b in t)
            correction = defects[t] * (-1 if (a, b) == (t[0], t[2]) else 1)
            fixed = d | {(a, b): d[a, b]-correction}
            assert all(fixed[i, j]+fixed[j, l] == fixed[i, l] for i, j, l in triangles)
        counts = [sum(v in t for t in bad) for v in range(k)]
        assert min(counts)*k <= 3*len(bad)
        checks += 1
    return {"vertices": k, "integer_cochains": checks, "sharp_nonzero_support": sharp}


if __name__ == "__main__":
    print(json.dumps([check(k) for k in range(3, 7)], indent=2))
