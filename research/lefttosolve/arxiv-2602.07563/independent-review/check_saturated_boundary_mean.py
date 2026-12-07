"""Check the endpoint mean against differentiated parent-thinning transitions."""
from fractions import Fraction as F
from functools import cache
from math import comb
import json
from pathlib import Path


def residual_jets(k, m):
    @cache
    def value(s, q):
        if not s:
            assert not q
            return F(1), F(0)
        b = F(s - 1, m)
        numerator = F(0)
        derivative = F(0)
        for h in range(q+1):
            weight = s * comb(q, h) * F(s-1, s)**h * F(1, s)**(q-h)
            for next_q, prob in ((h, 1-b), (h+1, b)):
                if weight*prob:
                    val, der = value(s-1, next_q)
                    numerator += weight*prob*val
                    derivative += weight*prob*der
        if q:
            val, der = value(s, q-1)
            numerator += q*val
            derivative += q*der
        reward = F(m*q, m-s)
        diag = s+q-reward
        ans = numerator/diag
        return ans, (derivative+reward*ans)/diag
    return value(k, 0)


def main():
    pairs = 0
    for k in range(2, 17):
        for g in sorted({1, 2, 3, k, 3*k, k*k}):
            m = k+g
            K = k-1
            h = F(g, g+1)
            mu = F(m*k, g)*sum((1-h**j)/j for j in range(1, k)) - F(k*K, g) + k*(1-h**K)
            val, der = residual_jets(k, m)
            assert mu == der/val
            assert 0 < mu <= F(k*K*(m-1), g*(g+1))
            pairs += 1
    out = {"rank_range": [2, 16], "distinct_shape_pairs": pairs,
           "surplus_choices_at_each_rank": ["1", "2", "3", "k", "3k", "k^2"],
           "tested": "exact residual value and derivative from the parent-thinning recurrence"}
    Path(__file__).with_name("SATURATED_BOUNDARY_MEAN_RECEIPT.json").write_text(json.dumps(out, indent=2)+"\n")
    print(pairs, "exact derivative checks")


if __name__ == "__main__":
    main()
