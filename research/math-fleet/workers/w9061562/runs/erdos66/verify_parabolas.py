"""Exact finite tests for the tagged parabola construction, using Python integers only."""
from array import array
from hashlib import sha256
import json
from pathlib import Path


def legendre(x, p):
    symbol = pow(x % p, (p - 1) // 2, p)
    return -1 if symbol == p - 1 else symbol


def coefficients(signs):
    k = len(signs)
    coeff = [0] * (2 * k)
    for j, left in enumerate(signs):
        for i, right in enumerate(signs):
            coeff[i + j] += left * right
    return coeff


def score(coeff, k):
    return max(abs(coeff[t]) + abs(coeff[t + k]) for t in range(k))


def find_h(p, k, cap=256):
    # All offsets ensure ordinary positive denominators and sums strictly below p.
    last = min(cap, (p - 2 * k) // 2)
    assert last >= 1
    characters = [legendre(i, p) for i in range(last + k)]
    best = None
    for h in range(1, last + 1):
        coeff = coefficients(characters[h:h+k])
        candidate = (score(coeff, k), h, coeff)
        if best is None or candidate < best:
            best = candidate
    return best


def check_exhaustive(p, k):
    deviation, h, coeff = find_h(p, k)
    rows = [(t, x, x*x*pow(h+t, -1, p) % p) for t in range(k) for x in range(p)]
    total = array('I', [0]) * (k * p * p)
    for tag, x, y in rows:
        for other, z, w in rows:
            index = (((tag + other) % k) * p + (x + z) % p) * p + (y + w) % p
            total[index] += 1
    symbols = [legendre(i, p) for i in range(p)]
    for t in range(k):
        for u in range(p):
            for v in range(p):
                expect = k + sum(coeff[s] * symbols[((2*h+s)*v-u*u) % p] for s in (t, t+k))
                assert expect == total[(t*p + u)*p + v]
    assert (min(total), max(total)) == (k-deviation, k+deviation)
    return dict(p=p, K=k, H=h, mode="exact enumeration", targets=len(total),
                pairs=len(rows)**2, minimum=min(total), maximum=max(total))


def mersenne_prime(exponent):
    assert exponent >= 3 and all(exponent % d for d in range(2, int(exponent**0.5) + 1))
    p = 2**exponent - 1
    state = 4
    for _ in range(exponent - 2):
        state = (state * state - 2) % p
    assert state == 0  # Lucas–Lehmer primality criterion
    return p


def check_certificate(exponent):
    p = mersenne_prime(exponent)
    k = (p.bit_length() - 1) // 4
    deviation, h, coeff = find_h(p, k)
    assert all((2*h+s) % p for s in range(2*k))
    return dict(p=str(p), K=k, H=h, mode="quadratic-character certificate",
                minimum=k-deviation, maximum=k+deviation, coefficient_l2=sum(x*x for x in coeff))


if __name__ == "__main__":
    results = [check_exhaustive(37, 7), check_exhaustive(79, 11), check_exhaustive(101, 13)]
    results += [check_certificate(e) for e in (61, 127, 521)]
    print(json.dumps(dict(script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          cases=results), indent=2))
