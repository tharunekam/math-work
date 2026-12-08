"""Construct least primitive offset certificates using only Python's standard library."""
import argparse
import json
from collections import defaultdict
from itertools import count
from math import isqrt, prod


def primitive_offsets(limit):
    values = set()
    a = 1
    while a < limit:
        b = 1
        while a + b < limit:
            for s in (a + b, 4 * a + b, a + 4 * b):
                if s < limit:
                    values.add(s)
            b *= 25
        a *= 9
    return values


def inert_primes():
    for p in count(3, 4):
        if all(p % d for d in range(3, isqrt(p) + 1, 2)):
            yield p


def choose_class(p, target, remaining):
    # If S = T mod p, both norm coordinates must vanish mod p, so only
    # T mod p^2 is available. Other nonzero norm residues lift freely.
    pp = p * p
    groups = defaultdict(list)
    for s in remaining:
        groups[s % p].append(s)
    best = None
    for r, group in groups.items():
        if best and len(group) < best[0]:
            continue
        freq = defaultdict(int)
        for s in group:
            freq[(s % pp) // p] += 1
        if r == target % p:
            digit = (target % pp) // p
        elif len(freq) < p:
            digit = 0
            while digit in freq:
                digit += 1
        else:
            digit = min(freq, key=lambda d: (freq[d], d))
        lift = r + digit * p
        score = len(group) - freq.get(digit, 0)
        key = (score, -r)
        if score and (best is None or key > best[:2]):
            best = (score, -r, lift, group)
    if best is None:
        return 0, 0, []
    _, _, lift, group = best
    return best[0], lift, [s for s in group if s % pp != lift]


def greedy_classes(target, remaining):
    primes = inert_primes()
    pool = [next(primes) for _ in range(20)]
    chosen = []
    while remaining:
        candidates = [(choose_class(p, target, remaining), p) for p in pool]
        (score, lift, covered), p = max(candidates, key=lambda e: (e[0][0], -e[1]))
        if score:
            chosen.append((p, lift, covered))
            remaining.difference_update(covered)
        pool.remove(p)
        pool.append(next(primes))
    return chosen


def distinct_classes(target, remaining):
    """Use one prime > m per offset, always coprime to its nonzero difference."""
    primes = inert_primes()
    m = len(remaining)
    chosen = []
    for s in sorted(remaining):
        p = next(p for p in primes if p > m and (target - s) % p)
        chosen.append((p, (s+p) % (p*p), [s]))
    return chosen


def root_pair(residue, p):
    if residue == 0:
        return 0, 0
    for x in range(1, p):
        c = (residue - x*x) % p
        y = pow(c, (p + 1) // 4, p)
        if y*y % p == c:
            return x, y
    raise AssertionError('nonzero residue has no norm representation')


def extend(a, m, b, p):
    return a + m * (((b-a) * pow(m, -1, p)) % p)


def center(a, m):
    return a if 2*a <= m else a-m


def coordinates(target, chosen, distinct):
    x, mx = 1, 2
    y, my = (2, 4) if target % 8 == 2 else (1, 2)
    for p, lift, _ in chosen:
        xp, yp = root_pair((lift-target) % p, p)
        x, y = extend(x, mx, xp, p), extend(y, my, yp, p)
        mx, my = mx*p, my*p
    x, y = center(x, mx), center(y, my)
    n0 = target+x*x+y*y
    restrictions = []
    for p, lift, covered in chosen:
        pp = p*p
        if x % p == 0:
            assert all((n0-s) % pp != 0 for s in covered)
            continue
        inv = pow((2*x*(mx//p)) % p, -1, p)
        forbidden = {(((s-n0)//p)*inv) % p for s in covered}
        permitted = (((lift-n0)//p) * inv) % p
        assert permitted not in forbidden
        restrictions.append((p, forbidden))
    if distinct:
        for k in range(len(chosen)+1):
            if all(k % p not in forbidden for p, forbidden in restrictions):
                return abs(x+mx*k), abs(y), 'short', k
        raise AssertionError('m single forbidden residues cannot cover m+1 lifts')
    # Fix heavily constrained small primes one at a time only if a short
    # simultaneous lift fails. The number of unresolved primes strictly falls.
    restrictions.sort(key=lambda t: len(t[1])/t[0], reverse=True)
    k0, step = 0, 1
    while True:
        for i in range(2049):
            delta = (i+1)//2 if i%2 else -i//2
            k = k0 + step*delta
            if all(k % p not in forbidden for p, forbidden in restrictions):
                return abs(x+mx*k), abs(y), 'short' if step == 1 else 'wheel', k
        p, forbidden = restrictions.pop(0)
        for i in range(p):
            delta = (i+1)//2 if i%2 else -i//2
            k = k0 + step*delta
            if k%p not in forbidden:
                k0, step = k, step*p
                break



def certificate(shape, b, d, distinct=False):
    left, right = [(1, 1), (4, 1), (1, 4)][shape]
    target = left * 9**b + right * 25**d
    smaller = primitive_offsets(target)
    size = len(smaller)
    chosen = (distinct_classes if distinct else greedy_classes)(target, smaller)
    x, y, method, k = coordinates(target, chosen, distinct)
    n = target+x*x+y*y
    if distinct:
        P = prod(p for p, _, _ in chosen)
        assert 0 <= k <= size and n <= target + 2*(8*P*(size+1))**2
    return dict(strategy="distinct" if distinct else "greedy",
                shape=[left,right], b=b, d=d, target=str(target),
                smaller_offsets=size, primes=[p for p, _, _ in chosen],
                assigned_counts=[len(g) for _, _, g in chosen],
                x_hex=hex(x), y_hex=hex(y), n_bits=n.bit_length(),
                lift_method=method, lift_multiplier_hex=hex(k))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('shape', type=int, choices=range(3))
    parser.add_argument('b', type=int)
    parser.add_argument('d', type=int)
    parser.add_argument('--distinct', action='store_true', help='guaranteed short lift with m distinct primes')
    args = parser.parse_args()
    if min(args.b, args.d) < 0:
        parser.error('exponents must be nonnegative')
    print(json.dumps(certificate(args.shape, args.b, args.d, args.distinct), indent=2))
