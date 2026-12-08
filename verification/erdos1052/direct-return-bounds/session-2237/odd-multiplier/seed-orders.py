"""Reproduce the two seed orders by modular arithmetic using the Python standard library."""
from math import isqrt
import json


def certificate(k, q, period):
    a = pow(53, 2**k, q)
    divisors = {d for j in range(1, isqrt(period) + 1) if period % j == 0
                for d in (j, period // j) if d < period}
    proper = {d: pow(a, d, q) for d in sorted(divisors)}
    assert proper and all(r != 1 for r in proper.values())
    assert pow(a, period, q) == 1
    assert period % 2 == 0 and pow(a, period // 2, q) == q - 1
    assert q % (3 * 2**(k + 2)) == 1 and (q + 1) % 53**2 == 0
    return {"level": k, "prime": q, "seed_residue": a, "order": period,
            "least_negative_exponent": period // 2, "proper_divisor_residues": proper}


if __name__ == "__main__":
    print(json.dumps([certificate(18, 210817253377, 402102),
                      certificate(24, 3453757685761, 34310)], indent=2))
