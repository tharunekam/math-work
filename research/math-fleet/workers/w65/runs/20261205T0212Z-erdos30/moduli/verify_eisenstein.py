"""Exact arithmetic checks and explicit Singer crops for the norm obstruction."""

import json
from itertools import combinations
from math import isqrt


def prime_factors(n):
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def norm(n):
    if n < 0:
        return False
    for v in range(isqrt(4 * n // 3) + 1):
        square = 4 * n - 3 * v * v
        root = isqrt(square)
        if root * root == square and (root - v) % 2 == 0:
            return True
    return False


def rho(k):
    j = 0
    while not (norm(k - 1 - 3 * j) or norm(k - 1 + 3 * j)):
        j += 1
    return j


def residue_profile(marks):
    k = len(marks)
    modulus = k * (k - 1) + 1
    assert k % 3 == 2 and marks[-1] - marks[0] < modulus
    present = bytearray(modulus)
    for i, a in enumerate(marks):
        for b in marks[:i]:
            assert present[a - b] == 0
            present[a - b] = 1
    double = hole = double_zero = hole_zero = 0
    for t in range(1, (modulus + 1) // 2):
        copies = present[t] + present[modulus - t]
        if copies == 0:
            hole += 1
            hole_zero += int(t % 3 == 0)
        if copies == 2:
            double += 1
            double_zero += int(t % 3 == 0)
    assert double == hole
    counts = [sum(a % 3 == i for a in marks) for i in range(3)]
    u, v = counts[0] - counts[2], counts[1] - counts[2]
    assert u * u - u * v + v * v == k - 1 + 3 * (double_zero - hole_zero)
    assert double >= rho(k)
    return dict(k=k, diameter=marks[-1] - marks[0], doubles=double,
                doubles_mod0=double_zero, holes_mod0=hole_zero,
                residue_counts=counts, required_doubles=rho(k))


def check_neighboring_moduli(marks):
    k = len(marks)
    canonical = k * (k - 1) + 1
    differences = {b - a for a, b in combinations(marks, 2)}
    counts = [sum(a % 3 == j for a in marks) for j in range(3)]
    u, v = counts[0] - counts[2], counts[1] - counts[2]
    prior = None
    total = 0
    for modulus in range(3, 3 * canonical + 7, 6):
        if modulus <= marks[-1] - marks[0]:
            continue
        z = sum(int(t in differences) + int(modulus - t in differences) - 1
                for t in range(3, (modulus + 1) // 2, 3))
        assert u * u - u * v + v * v == k - 1 + 3 * z + (modulus - canonical) // 2
        assert prior is None or z == prior - 1
        prior = z
        total += 1
    return total


def singer_marks(p):
    """Take the projective line spanned by 1 and X in F_p[X]/(X³-X-c)."""
    modulus = p * p + p + 1
    divisors = prime_factors(modulus)
    for c in range(1, p):
        if any((x ** 3 - x - c) % p == 0 for x in range(p)):
            continue

        def mul(a, b):
            t0, t1, t2 = a
            u0, u1, u2 = b
            cubic = t1 * u2 + t2 * u1
            quartic = t2 * u2
            return ((t0 * u0 + c * cubic) % p,
                    (t0 * u1 + t1 * u0 + cubic + c * quartic) % p,
                    (t0 * u2 + t1 * u1 + t2 * u0 + quartic) % p)

        def power(e):
            ans, base = (1, 0, 0), (0, 1, 0)
            while e:
                if e % 2:
                    ans = mul(ans, base)
                base = mul(base, base)
                e //= 2
            return ans

        if any(power(modulus // f)[1:] == (0, 0) for f in divisors):
            continue
        assert power(modulus)[1:] == (0, 0)
        points = []
        a, b, z = 1, 0, 0
        for exponent in range(modulus):
            if z == 0:
                points.append(exponent)
            a, b, z = c * z % p, (a + z) % p, b
        assert len(points) == p + 1
        return points, c
    raise AssertionError("No projective generator found among these trinomials")


def crop(p):
    points, c = singer_marks(p)
    modulus = p * p + p + 1
    seen = bytearray(modulus)
    for i, a in enumerate(points):
        for b in points[:i]:
            d = a - b
            assert seen[d] == seen[modulus - d] == 0
            seen[d] = seen[modulus - d] = 1
    assert sum(seen) == modulus - 1
    merged = [(points[(j + 1) % len(points)] - points[j - 1]) % modulus
              for j in range(len(points))]
    deleted = max(range(len(points)), key=merged.__getitem__)
    start = points[(deleted + 1) % len(points)]
    marks = sorted((a - start) % modulus for j, a in enumerate(points) if j != deleted)
    assert marks[-1] <= p * p - p
    result = residue_profile(marks)
    result.update(cubic_constant=c, deleted_mark=points[deleted], cut_at=start)
    if p <= 19:
        result["marks"] = marks
    return result


def main():
    small = 0
    neighboring = 0
    for k in (2, 5):
        for marks in combinations(range(17), k):
            if marks[-1] - marks[0] >= k * (k - 1) + 1:
                continue
            if len({a - b for a, b in combinations(marks, 2)}) != k * (k - 1) // 2:
                continue
            residue_profile(marks)
            neighboring += check_neighboring_moduli(marks)
            small += 1
    samples = [11, 983, 1193, 1913, 23087, 104021]
    for k in samples:
        assert k % 3 == 2 and prime_factors(k) == [k]
    ex = [crop(k) for k in (11, 983, 1193)]
    print(json.dumps(dict(sidon_rulers_verified=small, neighboring_moduli=neighboring,
                          norm_distances={k: rho(k) for k in samples},
                          singer_crops=ex), indent=2))


if __name__ == "__main__":
    main()
