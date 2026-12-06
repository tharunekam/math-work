"""Replay the finite dyadic Sidon construction through scale 116 with Python integers."""

from itertools import combinations
from math import comb, gcd, isqrt, prod


PREFIX = ((23, 28, 67), (29, 41, 3067), (42, 67, 9411937))
P = 80000000000117


def quota(j):
    denominator = (j + 2) ** 4
    k = 1 + isqrt(((1 << j) - 1) // denominator)
    assert (k - 1) ** 2 * denominator < 1 << j <= k * k * denominator
    return k


def prime_trial(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                       all(n % q for q in range(3, isqrt(n) + 1, 2)))


def check_prime():
    factors = [2, 2, 7, 17, 67, 2508466073]
    assert prod(factors) == P - 1 and all(prime_trial(q) for q in factors)
    assert pow(3, P - 1, P) == 1
    assert all(gcd(pow(3, (P - 1) // q, P) - 1, P) == 1 for q in set(factors))
    assert P % 4 == 1


def check_prefix():
    used_gaps = set()
    width = 0
    for j in range(23):
        selected = []
        gaps = set()
        for point in range(1 << j):
            extra = {point - earlier for earlier in selected}
            if not (extra & gaps or extra & used_gaps):
                selected.append(point)
                gaps.update(extra)
                if len(selected) == quota(j):
                    break
        assert len(selected) == quota(j) and len(gaps) == comb(len(selected), 2)
        used_gaps.update(gaps)
        width = max(width, selected[-1] - selected[0])
    assert width == 29
    for first, last, q in PREFIX:
        assert prime_trial(q) and width < q
        next_index = 0
        for j in range(first, last + 1):
            lo = next_index
            hi = lo + quota(j) - 1
            assert 0 <= lo <= hi < q
            span = 2 * q * (hi - lo) + pow(hi, 2, q) - pow(lo, 2, q)
            assert 0 <= span < 1 << j
            width = max(width, span)
            next_index = hi + 1
        print(f'Prefix {first}–{last}: q={q:,}, indices={next_index:,}, diameter={width:,}')
    assert width == 48030337572685
    return width


def check_special(width):
    p = P
    k68, k69, k70 = (quota(j) for j in range(68, 71))
    center = (p - 1) // 2
    left = -(k70 // 2)
    right = left + k70 - 1
    assert (3 * p + 1) % 4 == 0 and left <= 0 <= 1 <= right
    constant = (3 * p + 1) // 4
    center_width = max(left * (left - 1), right * (right - 1))
    assert pow(center, 2, p) == constant and (2 * center + 1) % p == 0
    runs = [(68, 0, k68 - 1, 0, (k68 - 1) ** 2),
            (69, p - k69, p - 1, 1, k69 ** 2),
            (70, center + left, center + right, constant, constant + center_width)]
    assert k68 - 1 < center + left <= center + right < p - k69
    for j, lo, hi, low_residue, high_residue in runs:
        assert hi - lo + 1 == quota(j) and 0 <= lo <= hi < p
        assert 0 <= low_residue <= high_residue < p
        spread = high_residue - low_residue
        assert 2 * spread < p and width < p - spread
        span = p * (hi - lo) + pow(hi, 2, p) - pow(lo, 2, p)
        assert 0 <= span < 1 << j
        print(f'Special {j}: residue spread={spread:,}, mark span={span:,}')
    return k68 + k69 + k70


def check_thirds(width, used):
    p = P
    cuts = [i * p // 3 for i in range(4)]
    sizes = [b - a for a, b in zip(cuts, cuts[1:])]
    spread = max(sizes) - 1
    assert sum(sizes) == p and min(sizes) == p // 3
    assert 2 * spread < p and p - spread > width
    late = []
    excesses = []
    for j in range(71, 117):
        k = quota(j)
        window = ((1 << j) - 1 - spread) // p + 1
        assert window > 0 and p * (window - 1) + spread < 1 << j
        windows = (p + window - 1) // window
        if windows > 1:
            excess = p - used - 3 * windows * (k - 1)
            assert not late and excess > 0
            excesses.append((excess, j))
            used += k
        else:
            assert p * (p - 1) + spread < 1 << j
            late.append(j)
    assert late[0] == 93
    # Translation smoothing with H = a^2 yields |sum rho| <= H - 1 + p/a.
    a = 32768
    assert 1 <= a * a <= p
    error = a * a - 1 + (p + a - 1) // a
    capacity = min(sizes) - error - used
    bins = [[], [], []]
    loads = [0, 0, 0]
    for j in reversed(late):
        b = min(range(3), key=loads.__getitem__)
        loads[b] += quota(j)
        bins[b].append(j)
    assert sorted(sum(bins, [])) == late and max(loads) <= capacity
    excess, worst = min(excesses)
    print(f'Window stages 71–92: smallest excess={excess:,} at {worst}; used={used:,}')
    print(f'Interval discrepancy allowance={error:,}; free indices per third >= {capacity:,}')
    for i, stages in enumerate(bins):
        print(f'Third {i}: {stages}, load={loads[i]:,}')
    print(f'Smallest final capacity slack={capacity-max(loads):,}')


def small_checks():
    total = 0
    for p in range(3, 120, 2):
        if not prime_trial(p):
            continue
        rho = [-1] * p
        for i in range(p):
            rho[i * i % p] += 1
        for d in range(p):
            correlation = sum(rho[r] * rho[(r + d) % p] for r in range(p))
            assert correlation == (p - 1 if d == 0 else -1)
        cuts = [i * p // 3 for i in range(4)]
        seen = set()
        for lo, hi in zip(cuts, cuts[1:]):
            points = [p * i + i * i % p for i in range(p) if lo <= i * i % p < hi]
            for x, y in combinations(points, 2):
                assert y - x >= p - (hi - lo - 1) and y - x not in seen
                seen.add(y - x)
        total += len(seen)
    print(f'Small-prime checks: all correlations and {total:,} colored ruler gaps.')


if __name__ == '__main__':
    check_prime()
    prefix_width = check_prefix()
    used = check_special(prefix_width)
    check_thirds(prefix_width, used)
    small_checks()
    print(f'117 blocks; largest={quota(116):,}; total={sum(map(quota, range(117))):,}.')
