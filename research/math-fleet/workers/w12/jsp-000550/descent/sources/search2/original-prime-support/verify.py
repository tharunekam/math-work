"""Exact endpoint and sign controls for the bounded rational relation."""
import json
from fractions import Fraction as Q
from math import gcd


def frac(value):
    return value - value.numerator // value.denominator


rows = 0
minimum_slack = 1
for u in range(2, 65):
    for v in range(1, u + 1):
        if gcd(u, v) != 1:
            continue
        j = (pow(v, -1, u) * (u // 2)) % u
        assert 1 <= j < u
        for D0 in [0, 1, 2, 9, 80, 10**6]:
            C = 16 * (D0 + 2)
            for pk in [C, Q(2 * C + 1, 2), C + 1]:
                for Dk in [-D0, 0, D0]:
                    for f in [Q(1, 4), Q(1, 2)]:
                        z = f / (u * (C + 1))
                        s = Q(j, u) + z
                        later = frac(u * s)
                        earlier = frac(v * s + Q(Dk, u) / pk)
                        assert 0 < later < 1 / Q(pk)
                        assert Q(1, 4) < earlier < Q(3, 4)
                        minimum_slack = min(minimum_slack, earlier - Q(1, pk))
                        rows += 1
print(json.dumps(dict(endpoint_controls=rows, least_earlier_slack=str(minimum_slack)),
                 sort_keys=True))
