"""Check constants and exact polynomial identities for the degree-free stability theorem."""
import json
from fractions import Fraction as F

eps = F(1, 10**6)
rho_error, alpha_error = F(1001, 100), F(20, 3)
alpha0, threshold = F(2, 5), F(751, 2000)
rho0 = alpha0 - rho_error * eps

# The difference of the squared lower bounds, divided by epsilon, decreases.
assert rho0 > 0 and 2 * alpha0 * rho_error - 8 - rho_error**2 * eps >= 0
# The alpha deviation follows from beta <= .02 - 3t/20 - t^2/2.
assert alpha_error * F(3, 20) == 1
deficit_factor = rho_error + alpha_error
mass_factor = deficit_factor / (rho0 - threshold)
assert mass_factor < 700
max_m = 700 * eps
min_core_degree = (threshold - max_m) / (1 - max_m)
assert min_core_degree > F(3, 8)
# e > (3e-1)*3/8 iff e<3; equality at e=3 is excluded by strictness.
assert 3 == (3 * 3 - 1) * F(3, 8)

lower_factor, upper_factor = 700 + 2 * alpha_error, 700 + 3 * alpha_error
assert upper_factor == 720 and lower_factor < 720
pmin, pmax = F(1, 5) - lower_factor * eps, F(1, 5) + upper_factor * eps
ratio_min = (F(1, 2) - 2 * pmax) / pmax
ratio_max = (F(1, 2) - 2 * pmin) / pmin
assert ratio_min >= F(49, 100) and ratio_max <= 1
missing_factor = (5 + F(3, 10) * 700) / F(49, 100)
assert missing_factor < 440
assert 440 + 700 == 1140 and upper_factor + 700 == 1420

def check_class_identities(p):
    s = sum(p)
    pairs = [p[i] + p[(i+2) % 5] for i in range(5)]
    assert sum(pairs) == 2 * s
    for i in range(5):
        cover = {(i+1) % 5, (i+2) % 5}
        assert sum(pairs[j] for j in cover) == s - p[i]
        assert sum(pairs[j] for j in range(5) if j not in cover) == s + p[i]
    r = [F(1, 2) - p[i] - p[(i+3) % 5] for i in range(5)]
    assert sum(a * b for a, b in zip(p, r)) == s / F(2) - sum(x*x for x in pairs) / F(2)
    m = 1 - s
    assert s/F(2) - F(2, 5)*s*s == F(1, 10) + F(3, 10)*m - F(2, 5)*m*m

# Degree <= 2, so the zero vector, e_i, 2e_i and e_i+e_j are unisolvent.
vectors = [[0]*5]
for i in range(5):
    for j in range(i, 5):
        p = [0]*5
        p[i] += 1
        p[j] += 1
        vectors.append(p)
    p = [0]*5
    p[i] = 1
    vectors.append(p)
for p in vectors:
    check_class_identities(p)
print(json.dumps({
    "range_epsilon": [0, str(eps)], "minimum_density_lower_bound": str(rho0),
    "discarded_mass_exact_factor_bound": str(mass_factor),
    "normalized_core_degree_strict_lower_bound": str(min_core_degree),
    "half_fraction_bounds": [str(ratio_min), str(ratio_max)],
    "high_missing_weight_factor_bound": str(missing_factor),
    "class_identities_unisolvent_points": len(vectors),
    "vertex_deletion_factor": 700, "high_missing_edge_factor": 440,
    "symmetric_difference_factor": 1140, "final_class_deviation_factor": 1420,
}, indent=2))
