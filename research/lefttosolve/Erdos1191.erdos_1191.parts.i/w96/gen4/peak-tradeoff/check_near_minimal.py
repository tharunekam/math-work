"""Replay finite early/late Sidon constructions with exact integer comparisons."""
from bisect import bisect_right
from math import isqrt, sqrt


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))


def next_prime(x):
    return next(k for k in range(x, 2 * x + 1) if prime(k))


def cyclic(p):
    assert prime(p)
    factors = {k for k in range(2, isqrt(p - 1) + 1) if (p - 1) % k == 0 and prime(k)}
    n = p - 1
    for k in factors:
        while n % k == 0:
            n //= k
    if n > 1:
        factors.add(n)
    g = next(a for a in range(2, p) if all(pow(a, (p - 1) // q, p) != 1 for q in factors))
    power = [1]
    for _ in range(1, p - 1):
        power.append(power[-1] * g % p)
    assert len(set(power)) == p - 1
    logs = {z: i for i, z in enumerate(power)}
    marks = [i + (p - 1) * ((i - z) % p) for i, z in enumerate(power)]
    return marks, power, logs


def joined(old, start, p):
    raw, powers, logs = cyclic(p)
    diameter = max(raw) - min(raw)
    if old:
        assert min(raw) + start - max(old) > max(diameter, max(old) - min(old))
    old_gaps = {b - a for a in old for b in old if b > a}
    assert len(old_gaps) * 2 == len(old) * (len(old) - 1)
    drop = set()
    for d in old_gaps:
        if d % p == 0 or d % (p - 1) == 0:
            continue
        residue = d * pow(powers[d % (p - 1)] - 1, -1, p) % p
        j = logs[residue]
        i = (j + d) % (p - 1)
        assert (raw[i] - raw[j] - d) % (p * (p - 1)) == 0
        if raw[i] - raw[j] == d:
            drop.add(i)
    assert len(drop) <= len(old_gaps)
    return sorted(start + v for i, v in enumerate(raw) if i not in drop)


def count_cross(early, late, x, n):
    assert max(late) <= n and min(late) > max(early)
    return sum(bisect_right(early, (x * y) // (n + x)) for y in late)


def replay(q):
    p = next_prime(q**3)
    small = q * (q - 1)
    large = p * (p - 1)
    rows = []
    for prescribed in (False, True):
        prefix = [0, 1, 4, 10] if prescribed else []
        if prescribed:
            start = small + 40
            x = 4 * small + 100
        else:
            start = 0
            x = (4 * small + 2) // 3
        n = 2 * large + x + 2
        early = joined(prefix, start, q)
        late = joined(prefix + early, large + x + 2, p)
        count = count_cross(early, late, x, n)
        if prescribed:
            assert count == len(early) * len(late)
        if q == 7:
            marks = prefix + early + late
            differences = {b - a for a in marks for b in marks if b > a}
            assert 2 * len(differences) == len(marks) * (len(marks) - 1)
            direct = sum(y * x >= (n + x) * v for y in late for v in early)
            assert direct == count
        rows.append((q, p, prescribed, x, n, len(early), len(late), count, round(count / sqrt(n * x), 6)))
    return rows


if __name__ == '__main__':
    for prime_q in (7, 13, 23, 41, 61):
        for row in replay(prime_q):
            print(*row)
