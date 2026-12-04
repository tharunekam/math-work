"""Build a represented Sun integer whose every permitted offset exceeds a cutoff."""

import argparse
import json
from math import isqrt


def prime(n):
    return n > 1 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


def restricted_sums(cutoff):
    sums = set()
    for scale3, scale5 in ((1, 1), (1, 4), (4, 1)):
        left = scale3
        while left + scale5 <= cutoff:
            right = scale5
            while left + right <= cutoff:
                sums.add(left + right)
                right *= 25
            left *= 9
    return sorted(sums)


def unit_square_pair(target, q):
    """Find one square-pair representation modulo q^2 using a lift from q."""
    roots = {t * t % q: t for t in range(q)}
    for x in range(q):
        y = roots.get((target - x * x) % q)
        if y is None:
            continue
        correction = (target - x * x - y * y) // q
        if x % q:
            x += q * (correction * pow(2 * x, -1, q) % q)
        else:
            y += q * (correction * pow(2 * y, -1, q) % q)
        assert (x * x + y * y - target) % (q * q) == 0
        return x, y
    raise ArithmeticError("unit modulo an odd prime lacked a square pair")


def extend_residue(old, period, value, modulus):
    step = (value - old) * pow(period, -1, modulus) % modulus
    return old + period * step


def build(cutoff):
    special = 1
    h = 0
    while special + 1 <= cutoff:
        h += 1
        special *= 9
    offset = special + 1
    x, y, period = 1, 2, 8
    used = set()
    blockers = []
    for s in restricted_sums(cutoff):
        q = 3
        while q in used or not prime(q) or (offset - s) % q == 0:
            q += 4
        used.add(q)
        blockers.append([s, q])
        rx, ry = unit_square_pair(s + q - offset, q)
        x = extend_residue(x, period, rx, q * q)
        y = extend_residue(y, period, ry, q * q)
        period *= q * q
    return {"B": cutoff, "n": offset + x * x + y * y,
            "representation": [0, h, 0, 0, x, y], "blockers": blockers}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoff", type=int)
    args = parser.parse_args()
    if args.cutoff < 2:
        parser.error("supply B >= 2")
    print(json.dumps(build(args.cutoff), separators=(",", ":")))
