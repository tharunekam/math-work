"""Exact Vega13 polynomial model for the registered H2 target.

Source: reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.lean
canonical blob: 053241fe29e533a5514c7462bfdb8b9093c7a82e
Variables 0..4 are Sum.inl 0..4; 5..12 are Sum.inr 0..7.
Numerical LP discovery is separate from exact coefficient verification.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
import json
from pathlib import Path

N = 13
MONOMIALS = list(combinations_with_replacement(range(N), 2))
S = [1] * N


def adj(x, y):
    if x < 5 and y < 5:
        return 2 <= (y + 5 - x) % 5 <= 3
    if x < 5 <= y:
        p, t = x, y - 5
        return ((t in [0, 3]) and p < 2) or ((t in [4, 1]) and 2 <= p < 4) or ((t in [2, 5]) and 4 <= p)
    if y < 5 <= x:
        return adj(y, x)
    a, b = x - 5, y - 5
    return ((a < 6 and b < 6 and ((a + 1) % 6 == b or (b + 1) % 6 == a))
            or (a == 6 and b in [0, 4, 2, 7]) or (b == 6 and a in [0, 4, 2, 7])
            or (a == 7 and b in [3, 1, 5, 6]) or (b == 7 and a in [3, 1, 5, 6]))


ADJ = [[int(adj(i, j)) for j in range(N)] for i in range(N)]
NEIGHBOR_MASKS = [sum(1 << j for j in range(N) if adj(i, j)) for i in range(N)]
INDEPENDENT_MASKS = [m for m in range(1 << N)
                     if all(not (m & NEIGHBOR_MASKS[i]) for i in range(N) if m >> i & 1)]
MAXIMAL_INDEPENDENT_MASKS = [m for m in INDEPENDENT_MASKS
                             if all(m >> i & 1 or m & NEIGHBOR_MASKS[i] for i in range(N))]


def mask_vector(mask):
    return [mask >> i & 1 for i in range(N)]


def linear_product(a, b):
    """Coefficients of (a*x)(b*x) in the documented monomial ordering."""
    return [a[i] * b[j] if i == j else a[i] * b[j] + a[j] * b[i]
            for i, j in MONOMIALS]


def quadratic(mask=(1 << N) - 1):
    return [2 * int(i != j and bool(mask >> i & 1) and bool(mask >> j & 1) and adj(i, j))
            for i, j in MONOMIALS]


S_SQUARED = linear_product(S, S)
DENSE_POLYNOMIAL = [25 * a - 4 * b for a, b in zip(quadratic(), S_SQUARED)]


def endpoint_margin(mask, j):
    """R = S^2 -25 Q(s), s_F=x_F, s_j=S/2-x(F), other entries zero."""
    if mask >> j & 1:
        raise ValueError("partial vertex must be outside full set")
    f = mask_vector(mask)
    gap = [1 - 2 * a for a in f]
    n = mask_vector(mask & NEIGHBOR_MASKS[j])
    cross = linear_product(gap, n)
    return [a - 25 * (b + c) for a, b, c in zip(S_SQUARED, quadratic(mask), cross)]


def endpoint_feasibility(mask, j):
    f = mask_vector(mask)
    return [
        {"name": f"half_minus_F_{mask}", "coefficients": [1 - 2 * a for a in f]},
        {"name": f"F_plus_{j}_minus_half_{mask}",
         "coefficients": [2 * a + 2 * int(i == j) - 1 for i, a in enumerate(f)]},
    ]


BASE_FORMS = []
for i in range(N):
    BASE_FORMS.append({"name": f"x{i}_nonnegative", "coefficients": [int(i == j) for j in range(N)]})
for m in MAXIMAL_INDEPENDENT_MASKS:
    BASE_FORMS.append({"name": f"independent_{m}_below_two_fifths", "coefficients": [2 - 5 * v for v in mask_vector(m)]})
for a, b in [(5, 6), (5, 8), (8, 9)]:
    BASE_FORMS.append({"name": f"symmetry_x{a}_ge_x{b}", "coefficients": [int(i == a) - int(i == b) for i in range(N)]})
BASE_FORMS.append({"name": "pentagon_at_least_half", "coefficients": [1 if i < 5 else -1 for i in range(N)]})


def generators(forms, include_density=True):
    """Nonnegative polynomial generators; names carry their proof obligations."""
    result = []
    for a, b in combinations_with_replacement(range(len(forms)), 2):
        result.append({"kind": "linear_product", "indices": [a, b],
                       "coefficients": linear_product(forms[a]["coefficients"], forms[b]["coefficients"])})
    if include_density:
        result.append({"kind": "density", "coefficients": DENSE_POLYNOMIAL})
    return result


def evaluate(coefficients, weights):
    return sum(c * weights[i] * weights[j] for c, (i, j) in zip(coefficients, MONOMIALS))


def exact_identity(gens, multipliers, target):
    if len(gens) != len(multipliers):
        return False
    if any(Fraction(a) < 0 for a in multipliers):
        return False
    return all(sum(Fraction(a) * g["coefficients"][k] for a, g in zip(multipliers, gens)) == target[k]
               for k in range(len(MONOMIALS)))


def write_model(destination=None):
    out = {
        "target": "Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2",
        "prerequisite_blob": "053241fe29e533a5514c7462bfdb8b9093c7a82e",
        "vertex_labels": [f"p{i}" for i in range(5)] + [f"t{i}" for i in range(8)],
        "monomials": MONOMIALS, "adjacency": ADJ,
        "independent_masks": INDEPENDENT_MASKS,
        "maximal_independent_masks": MAXIMAL_INDEPENDENT_MASKS,
        "base_forms": BASE_FORMS, "density_polynomial": DENSE_POLYNOMIAL,
        "source_scope": "Exact graph transcription; polynomial data only, not a proof of H2.",
    }
    path = Path(destination) if destination else Path(__file__).with_name("graph-model.json")
    path.write_text(json.dumps(out, indent=2) + "\n")
    return path


if __name__ == "__main__":
    print(write_model())
    print({"vertices": N, "edges": sum(map(sum, ADJ)) // 2,
           "independent_sets": len(INDEPENDENT_MASKS), "maximal_independent_sets": len(MAXIMAL_INDEPENDENT_MASKS),
           "linear_forms": len(BASE_FORMS), "monomials": len(MONOMIALS)})
