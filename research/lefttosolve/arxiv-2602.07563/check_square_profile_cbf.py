"""Exact obstruction to a complete Bernstein logarithm of the square profile."""
from fractions import Fraction as F
from functools import lru_cache
import json

@lru_cache(None)
def c(s, d, r):
    if d == 0:
        return F(r == 0)
    if d > r:
        return F(0)
    return (c(s + 1, d, r - 1) + c(s, d - 1, r - 1) - c(s, d, r - 1)) / (s * d)

f = [sum((c(1, d, r) for d in range(r + 1)), F(0)) for r in range(14)]
ell = [F(0)] * 14
for r in range(1, 14):
    ell[r] = f[r] - sum((j * ell[j] * f[r - j] for j in range(1, r)), F(0)) / r
moments = [(-1) ** i * ell[i + 1] for i in range(13)]
assert moments[:5] == [F(1), F(1, 2), F(23, 48), F(305, 576), F(17893, 29160)]
assert all(x > 0 for x in moments)
a = [3, -229, 2267, -7144, 9165, -5077, 1000]
witness = sum((a[i] * a[j] * moments[i+j] for i in range(7) for j in range(7)), F(0))
expected = F(-775593639862942946108339690128082771381319335627,
             231692905339388430476300993219788800000000000000)
assert witness == expected and witness < 0
print(json.dumps({"exact_coefficients": 13, "initial_moments": [str(x) for x in moments[:5]],
                  "hankel_dimension": 7, "integer_vector": a,
                  "quadratic_form": str(witness), "complete_bernstein_obstruction": True,
                  "ordinary_bernstein_claim": False, "full_problem_solved": False}, sort_keys=True))
