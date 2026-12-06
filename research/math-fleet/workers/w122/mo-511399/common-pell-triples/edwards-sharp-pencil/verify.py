"""Replay the rational-origin identities and all 156 longer Pell checks."""
import json
from math import gcd, isqrt, lcm
from pathlib import Path
from sympy import factorint


def fundamental_trace(discriminant, limit):
    root = isqrt(discriminant)
    if root * root == discriminant:
        return None
    m, denominator, coefficient = 0, 1, root
    p, previous_p, q, previous_q = 1, 0, 0, 1
    while True:
        p, previous_p = coefficient * p + previous_p, p
        q, previous_q = coefficient * q + previous_q, q
        if p > limit:
            return None
        if p * p - discriminant * q * q == 1:
            return p
        m = denominator * coefficient - m
        denominator = (discriminant - m * m) // denominator
        coefficient = (root + m) // denominator


def check_chart(a, b, c, digits):
    assert b == a + 1 < c
    primes = sorted(set(factorint(c - a)) | set(factorint(c - b)))
    classes = [1]
    for prime in primes:
        classes += [prime * e for e in classes]
    step, shift = 2 * a * b, a + b
    limit = step * 10**digits + shift
    hits = set()
    candidate_count = unit_count = 0
    for e in classes:
        # Intentionally use the unnormalized discriminant for an independent replay.
        first = fundamental_trace(a * b * e, limit)
        if first is None:
            continue
        unit_count += 1
        trace, previous = first, 1
        while trace <= limit:
            if trace > shift and (trace - shift) % step == 0:
                x = (trace - shift) // step
                square = (1 + a*x) * (1 + b*x) * (1 + c*x)
                candidate_count += 1
                if isqrt(square)**2 == square:
                    hits.add(x)
            trace, previous = 2 * first * trace - previous, trace
    return dict(triple=[a, b, c], digits=digits, classes=len(classes),
                units=unit_count, candidates=candidate_count, x=sorted(hits))


def sharp_witness():
    p, q, h, k, z = 19, 64, 76, 1, 304
    a, b, c = h, h - p*k, h - q*k
    step = lcm(a, b, c)
    assert gcd(h, k) == 1 and h > q*k and step == 228
    assert [step // v for v in (a, b, c)] == [3, 4, 19]
    assert (k*z - h) // step == 1 and (k*z - h) % step == 0
    assert (1+3) * (1+4) * (1+19) == 20**2
    for x, root in [(14, 31863), (702, 11087335), (2465, 72931956)]:
        assert (1+3*x) * (1+4*x) * (1+29587*x) == root**2


if __name__ == "__main__":
    certificate = json.loads(Path(__file__).with_name("certificate.json").read_text())
    sharp_witness()
    groups = certificate["long_checks"]
    assert len(groups) == 156
    for group in groups:
        assert check_chart(*group["triple"], group["digits"]) == group
    assert sum(g["candidates"] for g in groups) == 29085
    assert sum(g["classes"] for g in groups) == 30904
    assert check_chart(3, 4, 29587, 500) == certificate["longest_check"]
    print("Verified 156 hundred-digit searches, the five-hundred-digit search and the witnesses.")
