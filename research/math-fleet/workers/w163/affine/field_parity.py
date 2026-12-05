"""Verify the local syndrome for translation-invariant templates over F_2^m."""

import itertools
import json


def dot(u, v):
    return (u & v).bit_count() % 2


def line(a, b, c):
    return tuple(sorted((a ^ b, a ^ c, b ^ c)))


def normal(triple):
    direction = line(*triple)
    return next(u for u in range(1, 8) if all(dot(u, v) == 0 for v in direction))


def audit():
    tetrahedra = list(itertools.combinations(range(8), 4))
    planar = independent = mismatches = 0
    for template in range(128):
        syndrome = 0
        for u in range(1, 8):
            if (template >> (u - 1)) & 1:
                syndrome ^= u
        for tetra in tetrahedra:
            v = tetra[0] ^ tetra[1] ^ tetra[2] ^ tetra[3]
            observed = sum((template >> (normal(t) - 1)) & 1
                           for t in itertools.combinations(tetra, 3)) % 2
            if v:
                independent += 1
            else:
                planar += 1
            mismatches += observed != dot(syndrome, v)
    assert mismatches == 0
    return {"ambient_space": "F_2^3", "templates": 128,
            "tetrahedra_per_template": len(tetrahedra), "planar_checks": planar,
            "affinely_independent_checks": independent, "mismatches": mismatches}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
