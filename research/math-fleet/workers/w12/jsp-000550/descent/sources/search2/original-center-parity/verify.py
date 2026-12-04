"""Check the centered divisibilities and the two-diagonal defect bound."""
from fractions import Fraction
from math import gcd, lcm, prod
import json


def block(start, length):
    entries = range(start + 1, start + length + 1)
    return prod(entries), lcm(*entries)


counts = dict(even=0, odd=0, nontrivial_square=0, defect_budget=0,
              strict_one_way_with_overlap=0)
for k in range(2, 29):
    lam = lcm(*range(1, k + 1))
    short = lcm(*range(1, (k - 1 if k % 2 == 0 else (k - 1) // 2) + 1))
    blocks = [block(start, k) for start in range(151)]
    for m, (later_product, later_lcm) in enumerate(blocks):
        for n, (early_product, early_lcm) in enumerate(blocks[:m]):
            delta, reflected = m - n, m + n + k + 1
            budget = lam // lcm(k, gcd(lam, lcm(delta, reflected)))
            defect = Fraction(later_product // later_lcm, early_product // early_lcm)
            assert budget % (defect.numerator * defect.denominator) == 0
            counts["defect_budget"] += 1
            ratio = Fraction(later_product, early_product)
            b, a = ratio.numerator, ratio.denominator
            if early_lcm % later_lcm == 0:
                assert budget % b == 0
                if early_lcm != later_lcm and delta < k:
                    counts["strict_one_way_with_overlap"] += 1
            if delta < k:
                continue
            if k % 2 == 0:
                g = gcd(2 * n + k + 1, 2 * m + k + 1)
                target = b - a
                counts["even"] += 1
            else:
                x, y = n + (k + 1) // 2, m + (k + 1) // 2
                g = gcd(x, y)
                q, r = x // g, y // g
                target = b * q - a * r
                assert 0 < target < b * q
                assert x * x < short * short * b * q ** 3
                counts["odd"] += 1
            divisor = (g // gcd(g, short)) ** 2
            assert target % divisor == 0
            counts["nontrivial_square"] += divisor > 1
print(json.dumps(counts, sort_keys=True))
