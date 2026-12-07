"""Replay finite moment stages and every unsafe rational slope in a bounded box."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd
from json import dumps


def signs(h):
    return [1] * (h - 1) + [-1] * (h - 1) + [1, -1]


def code(h):
    r = signs(h)
    first = [(2 * h + 1) ** i for i in range(2 * h - 1)]
    return first + [sum(a * b for a, b in zip(r, first))]


def checked_h(row, h):
    assert len(row) == len(set(row)) and min(row) >= 0
    seen = set()
    for tup in combinations_with_replacement(row, h):
        total = sum(tup)
        assert total not in seen
        seen.add(total)
    return len(seen)


def make_stage(h, N, d, old):
    r = signs(h)
    coeff = code(h)
    base = 1 + 2 * h * max(coeff) * N ** (2 * h - 1)
    residues = []
    for t in range(1, N + 1):
        first = [t ** (2 * h + i) for i in range(2 * h - 1)]
        residues.append(first + [sum(a * b for a, b in zip(r, first)) - d])
    scale = 1 + 4 * h * (1 + max(old, default=0) + max(abs(x) for w in residues for x in w))
    blocks = []
    for t, low in enumerate(residues, 1):
        tag = sum((base * t) ** k for k in range(2 * h))
        sites = [scale * tag * c + x for c, x in zip(coeff, low)]
        assert sum(a * b for a, b in zip(r, sites)) == d
        assert min(sites) > max(old, default=0)
        blocks.append(sites)
    return blocks


def rational(h, p, q, offset):
    r = signs(h)
    c = code(h)
    left = p
    levels = []
    for sg in r:
        k = min(q - 1, left) if sg == 1 else 0
        levels.append(k)
        left -= k
    assert left == 0
    inv = pow(p, -1, q) if q > 1 else 0
    low = [(inv * (k - offset)) % q for k in levels]
    low[-1] = sum(a * b for a, b in zip(r, low[:-1])) - 1
    scale = q * (1 + 4 * h * (1 + max(map(abs, low))))
    sites = [scale * a + b for a, b in zip(c, low)]
    shift = Fraction(2 * offset + 1, 2 * q)
    image = [(Fraction(p * x, q) + shift).__floor__() for x in sites]
    assert len(set(image)) == len(image)
    assert sum(a * b for a, b in zip(r, sites)) == 1
    assert sum(a * b for a, b in zip(r, image)) == 0
    return checked_h(sites, h)


def main():
    stages, witnesses, checked = [], 0, 0
    for h in (2, 3, 4):
        old = [1, 3]
        for n, d in ((3, 1), (2, 3)):
            blocks = make_stage(h, n, d, old)
            old += [value for block in blocks for value in block]
            sums = checked_h(old, h)
            stages.append(dict(h=h, slots=len(old), discrepancy=d, sums=sums))
        for q in range(2, 11):
            for p in range(1, h * (q - 1) + 1):
                if gcd(p, q) != 1:
                    continue
                for offset in range(q):
                    checked += rational(h, p, q, offset)
                    witnesses += 1
    print(dumps(dict(stages=stages, rational_gadgets=witnesses, checked_rational_h_sums=checked), indent=2))


if __name__ == '__main__':
    main()
