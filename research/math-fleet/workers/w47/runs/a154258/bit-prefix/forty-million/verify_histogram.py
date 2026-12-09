"""Independently verify every histogram bin by translating packed prime bits."""
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


def eligible_shifts(cap):
    fibonacci = [0, 1]
    while fibonacci[-1] <= cap:
        fibonacci.append(fibonacci[-1] + fibonacci[-2])
    return sorted({
        a + b * b
        for a in fibonacci[2:] for b in fibonacci[2:]
        if a + b * b <= cap and (a % 2 or b % 2)
    })


def prime_bits(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:3] = bytes(3)
    for p in range(2, isqrt(limit) + 1):
        if p == 2 or flags[p]:
            flags[p*p::p] = bytes(1 + (limit - p*p) // p)
    packed = bytearray(limit // 8 + 1)
    for p in range(3, limit + 1, 2):
        if flags[p]:
            packed[p // 8] |= 1 << (p % 8)
    return packed


def verify():
    observed = json.loads((HERE / 'sharp-histogram.json').read_text())
    first, last, cap = (observed[k] for k in ['first', 'last', 'cap'])
    primes = prime_bits(last)
    shifts = eligible_shifts(cap)
    total, first_at = {}, {}
    for start in range(first, last + 1, 100_000):
        end = min(start + 99_999, last)
        origin = 8 * ((start - cap) // 8)
        chunk = int.from_bytes(primes[origin // 8:end // 8 + 1], 'little')
        uncovered = ((1 << (end - start + 1)) - 1) << (start - origin)
        for u in shifts:
            covered = (chunk << u) & uncovered
            if covered:
                total[u] = total.get(u, 0) + covered.bit_count()
                first_at.setdefault(u, origin + (covered & -covered).bit_length() - 1)
                uncovered ^= covered
            if not uncovered:
                break
        assert not uncovered, (start, end)
    histogram = {r['u']: (r['count'], r['first']) for r in observed['histogram']}
    assert {u: (v, first_at[u]) for u, v in total.items()} == histogram
    assert len(shifts) == observed['eligibleShifts']
    assert sum(total.values()) == last - first + 1 == observed['checked']
    u = max(total)
    n = first_at[u]
    assert (u, total[u], n, n-u) == (142273, 1, 39352194, 39209921)
    print(f'{len(total)} attained least shifts, {sum(total.values())} inputs, sharp cutoff {u} at {n}')


if __name__ == '__main__':
    verify()
