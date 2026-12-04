"""Verify a compact certificate by independently enumerating all four exponents."""

import argparse
import json
from math import isqrt


def smooth_squares(odd_square, cutoff):
    values = set()
    two_part = 1
    while two_part <= cutoff:
        value = two_part
        while value <= cutoff:
            values.add(value)
            value *= odd_square
        two_part *= 4
    return values


def verify(cert):
    cutoff, n = cert["B"], cert["n"]
    a, b, c, d, x, y = cert["representation"]
    assert all(isinstance(z, int) and z >= 0 for z in (a, b, c, d, x, y))
    assert n == (2**a * 3**b)**2 + (2**c * 5**d)**2 + x*x + y*y
    assert n > cutoff >= 2 and n % 8 == 7
    blockers = dict(cert["blockers"])
    assert len(blockers) == len(cert["blockers"])
    residues = {(i*i + j*j) % 8 for i in range(8) for j in range(8)}
    offsets = {u+v for u in smooth_squares(9, cutoff)
               for v in smooth_squares(25, cutoff) if u+v <= cutoff}
    used = set()
    for offset in offsets:
        if (n - offset) % 8 not in residues:
            continue
        q = blockers[offset]
        assert q >= 3 and q % 4 == 3
        assert all(q % t for t in range(2, isqrt(q)+1))
        assert (n - offset) % (q*q) == q
        used.add(offset)
    assert used == set(blockers)
    print(f"verified cutoff={cutoff}, n_decimal_digits={len(str(n))}, "
          f"distinct_offsets={len(offsets)}, modulo_8_excluded={len(offsets)-len(used)}, "
          f"exact_odd_valuation_blockers={len(used)}, largest_prime={max(blockers.values())}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate")
    args = parser.parse_args()
    with open(args.certificate) as f:
        verify(json.load(f))
