"""Exact finite algebra and parameter checks for the spatial fourth-moment completion."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
import json
import random


def project_color_degrees(coefficients, colors):
    """Euclidean projection of unordered pair coefficients to zero color degrees."""
    result = dict(coefficients)
    size = len(colors) // 2
    sites = [list(range(c, len(colors), 2)) for c in (0, 1)]
    for group in sites:
        degree = {i: sum(result[tuple(sorted((i, j)))] for j in group if j != i) for i in group}
        total_degree = sum(degree.values())
        additive = {i: (degree[i] - total_degree / (2 * (size - 1))) / (size - 2) for i in group}
        for i, j in combinations(group, 2):
            result[i, j] -= additive[i] + additive[j]
    left, right = sites
    rows = {i: sum(result[tuple(sorted((i, j)))] for j in right) for i in left}
    columns = {j: sum(result[tuple(sorted((i, j)))] for i in left) for j in right}
    total = sum(rows.values())
    for i in left:
        for j in right:
            result[tuple(sorted((i, j)))] -= (rows[i] + columns[j]) / size - total / size**2
    return result


def check_population_decomposition(t, m, seed):
    n = 2 * t * m
    colors = [i % 2 for i in range(n)]
    randomizer = random.Random(seed)
    original = {edge: Q(randomizer.randrange(-5, 6)) for edge in combinations(range(n), 2)}
    f = project_color_degrees(original, colors)
    pair = lambda i, j: Q(0) if i == j else f[tuple(sorted((i, j)))]
    populations = [list(range(2 * block * m + c, 2 * (block + 1) * m, 2))
                   for block in range(t) for c in (0, 1)]
    for site in range(n):
        for color in (0, 1):
            assert sum(pair(site, j) for j in range(color, n, 2)) == 0
    constants = [[Q(0) for _ in populations] for _ in populations]
    mixed = [[Q(0) for _ in populations] for _ in range(n)]
    norm_constant = Q(0)
    norm_mixed = Q(0)
    row_sum_energy = Q(0)
    for j, group in enumerate(populations):
        for l, other in enumerate(populations):
            rows = [sum(pair(i, k) for k in other) for i in group]
            total = sum(rows)
            rowscale = m - 1 if j == l else m
            constant = total / (m * rowscale)
            constants[j][l] = constant
            norm_constant += m * rowscale * constant**2 / 2
            for i, row in zip(group, rows):
                coefficient = (row - total / m) / (m - 2 if j == l else m)
                mixed[i][l] = coefficient
                norm_mixed += (m - 2 if j == l else m) * coefficient**2
                row_sum_energy += row**2 / m
    for j, group in enumerate(populations):
        for color in (0, 1):
            target = constants[j][j] if j % 2 == color else 0
            assert m * sum(constants[j][l] for l in range(color, 2*t, 2)) == target
            for i in group:
                target = 2 * mixed[i][j] / m if j % 2 == color else 0
                assert sum(mixed[i][l] for l in range(color, 2*t, 2)) == target
    assert norm_constant + norm_mixed <= Q(m, m - 2) * row_sum_energy
    return {"t": t, "m": m, "margins": "exact", "mixed_plus_constant": str(norm_mixed + norm_constant),
            "row_projection_upper": str(Q(m, m-2) * row_sum_energy)}


def check_parameters(exponent):
    K = 2**20
    t = 2**exponent
    r = K * t
    B = t * r * (2*r - 1) // 2
    m = B // 2
    n = t * B
    p = Q(r, B)
    M = 128 * t * isqrt(r)
    assert isqrt(r)**2 == r and 8*M < n//2
    assert m >= 258 and r >= 128 and p <= Q(1, 256)
    projection_error = Q(16*M, n)
    incidence_error = Q(64, M) + 16*projection_error + Q(32, r*r)
    assert Q(3, r) + projection_error + incidence_error + Q(1, 512) <= Q(1, 256)
    cross_cost = Q(262144, M) + Q(1048576*M, n) + Q(140288, r*r)
    high_frequency_cost = Q(t*t, 2*M*M)
    spatial_weight = Q(4096*M*t, n*n) * p*p
    assert 2 * spatial_weight < p**4 / 1024
    spatial_cost = Q(40960*M*t, n)
    remaining = Q(1, 32*r) - 8*p - cross_cost - high_frequency_cost - spatial_cost
    assert remaining > Q(1, 64*r)
    # Independent direct check of the preceding weighted fourth-moment budget.
    rho = Q(1, 64)
    previous_margin = (Q(1, 16*r) - Q(4, B)
        - (86424*isqrt(t) + 332304)*p - 884896*p*p - Q(4032, r*r) - Q(168, K*r)/rho)
    assert previous_margin > Q(1, 32*r)
    return {"t_exponent": exponent, "r_exponent": 20+exponent, "M": str(M),
            "previous_scaled_margin": str(r*previous_margin),
            "final_scaled_margin_lower": str(r*remaining),
            "proved_lower": "1/64", "local_fourth_perturbation": "below p^4/1024"}


def check_polarization():
    rng = random.Random(30)
    for _ in range(30):
        aa, bb, ab = (Q(rng.randrange(-20, 21), 7) for _ in range(3))
        plus, minus = aa + bb + 2*ab, aa + bb - 2*ab
        assert plus**2 + minus**2 == 2*(aa+bb)**2 + 8*ab**2
    return "30 exact rational cases"


result = {
    "scope": "Exact diagnostic for the ordinary proof of the stated degree-four pair moment construction. The Erdos30 target remains open.",
    "population_checks": [check_population_decomposition(3, 5, 17), check_population_decomposition(4, 7, 31)],
    "spatial_polarization": check_polarization(),
    "parameters": [check_parameters(80), check_parameters(82), check_parameters(100)],
    "arithmetic": "all checks use integer or Fraction arithmetic",
}
print(json.dumps(result, indent=2))
