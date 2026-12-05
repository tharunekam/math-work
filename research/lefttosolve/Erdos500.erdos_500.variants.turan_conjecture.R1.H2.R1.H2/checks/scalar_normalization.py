"""Finite rational checks of error_scaled and half_avoids in the W390 proof."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path


def check_normalization():
    cases = 0
    for n in range(1, 17):
        for r in range(n + 1):
            for k in range(1, 8):
                for l in range(4):
                    for delta in (Fraction(0), Fraction(1, 256), Fraction(1, 17), Fraction(1)):
                        upper = 256 * delta * n**4
                        common = n**2 * (((l+1)*4*r+n)*n**l*n**k + ((l+1)*2*n**l)*(n*(n-r)**k))
                        coeff = (l+1)*n**l*k*n**(k-1)
                        scale = (l+1)*n**(k+l)*n**3
                        bound = scale * (256*k*delta + Fraction(4*r, n) + Fraction(1, l+1) + 2*(1-Fraction(r, n))**k)
                        assert coeff*upper + common == bound, (n, r, k, l, delta)
                        assert coeff*int(upper) + common <= bound
                        cases += 1
    return cases


def check_avoidance():
    cases = 0
    for n in range(25):
        for k in range(22):
            for size in range(n + 1):
                if 2*k*size <= n:
                    assert n**k <= 2*(n-size)**k, (n, k, size)
                    cases += 1
    return cases


if __name__ == '__main__':
    report = {
        'scalar_identity_grid': '1 <= n <= 16, 0 <= r <= n, 1 <= k <= 7, 0 <= l <= 3; delta in {0,1/256,1/17,1}',
        'scalar_identity_and_floor_inequality_cases': check_normalization(),
        'half_avoidance_grid': '0 <= n <= 24, 0 <= k <= 21, 0 <= B <= n, 2*k*B <= n',
        'half_avoidance_admissible_cases': check_avoidance(),
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
