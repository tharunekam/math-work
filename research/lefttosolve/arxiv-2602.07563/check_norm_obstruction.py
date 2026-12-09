"""Exact obstruction to one proposed proof norm, not to Wastlund's conjecture."""
from fractions import Fraction as F
from math import comb, factorial
import json

k, n, d, ell, u = 11, 12, 1, 2, F(1, 2)
values = [F(0)] * (k + 1)
for i in range(d, k + 1):
    a = F(n * i, k * (n - k + i))
    rhs = F(factorial(i) // factorial(i - ell)) if i >= ell else F(0)
    values[i] = (rhs + i * (1 - a * u) * values[i - 1]) / (i - (i - d) * a * u)
    assert (i - (i - d) * a * u) * values[i] - i * (1 - a * u) * values[i - 1] == rhs

differences = values[:]
coefficients = []
weighted_norm = F(0)
for r in range(k + 1):
    coefficients.append(differences[0] / factorial(r))
    weighted_norm += abs(differences[0]) * comb(k, r)
    differences = [differences[j + 1] - differences[j] for j in range(len(differences) - 1)]

for i in range(k + 1):
    assert values[i] == sum(coefficients[r] * F(factorial(i) // factorial(i - r)) for r in range(i + 1))
input_norm = F(factorial(k) // factorial(k - ell))
ratio = d * weighted_norm / input_norm
assert ratio == F(699167237, 637559136) > 1
print(json.dumps({"k": k, "n": n, "d": d, "ell": ell, "u": str(u),
                  "weighted_norm_ratio_times_d": str(ratio),
                  "row_equations_exact": True, "Newton_reconstruction_exact": True}, indent=2))
