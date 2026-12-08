"""Replay the balanced-support, affine and finite-graph witnesses using integers."""
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial, isqrt
from pathlib import Path
import argparse
import hashlib
import json


def require(ok, message):
    if not ok:
        raise ValueError(message)


def tri(n):
    return n * (n - 1) // 2


@cache
def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def profiles(m, first_shift=2):
    root = (1 + isqrt(8 * m + 1)) // 2
    for h in range(first_shift, 6):
        if any(isqrt(8 * (m - j) + 1) ** 2 == 8 * (m - j) + 1 for j in range(2, h)):
            continue
        x = m - h
        for s in range(root - 1, root + 4):
            if tri(s - 2) < x < tri(s) and (tri(s - 1) < x or (tri(s - 1) - x) % 2):
                yield h, s, (tri(s) - x + 1) // 2


def dense_count(q, f, r, s):
    # ways[k] counts ordered slot samples using k different labels.
    ways = [1] + [0] * min(r, q)
    for t in range(r):
        for k in range(min(t + 1, q, r), 0, -1):
            ways[k] = (k * f - t) * ways[k] + (q - k + 1) * f * ways[k - 1]
        ways[0] = 0
    scale = factorial(r)
    require(all(v >= 0 and v % scale == 0 for v in ways), "unordered sample count")
    ways = [v // scale for v in ways]
    require(sum(ways) == choose(q * f, r), "one-role samples")
    pairs = [0] * (min(s, 2 * (len(ways) - 1)) + 1)
    for i, a in enumerate(ways):
        for j in range(min(len(ways), len(pairs) - i)):
            pairs[i + j] += a * ways[j]
    cumulative = list(accumulate(pairs))
    return sum(v * cumulative[min(s - i, len(pairs) - 1)] for i, v in enumerate(pairs))


@cache
def capacity(q, r, s, expanded=False):
    # At most 6q+5 cells suffice for all four orders 4q,...,4q+3.
    best = 0
    for exact in (False, True):
        copies = (8, 9, 7, 10, 6, 11, 5, 4, 3, 2, 1) if expanded else (8, 9, 7, 10, 6, 11)
        for f in copies:
            count = f * q
            if count < r:
                continue
            den_pair = (count - 1) ** 4
            cross = 2 * (f - 1) * (count - 1) - (f - 1) ** 2
            num_pair = choose(count, 2) * cross ** 2
            if count - num_pair // den_pair <= best:
                continue
            den_dense = choose(count, r) ** 3
            if exact:
                num_dense = dense_count(q, f, r, s)
            else:
                k, extra = divmod(s, 4)
                num_dense = (choose(4 * q, s) * choose(f * k, r) ** (4 - extra)
                             * choose(f * (k + 1), r) ** extra)
            lost = (num_dense * den_pair + num_pair * den_dense) // (den_pair * den_dense)
            best = max(best, count - lost)
            if best >= 6 * q + 5:
                return best
    return best


def exceptions(m, expanded=False):
    low, high = 25 * m + 1, 512 * m - 1
    intervals = [[], []]
    for h, s, r in profiles(m, 1 if expanded else 2):
        for n in range(isqrt(2 * low) - 1, isqrt(2 * high) + 6):
            c = tri(n) + h
            intervals[c % 2].append((c - 2 * capacity(n // 4, r, s, expanded), c))
    holes = set()
    for parity, candidates in enumerate(intervals):
        cursor = low + (parity - low) % 2
        for start, end in sorted(candidates):
            if start > high:
                break
            holes.update(range(cursor, min(start, high + 1), 2))
            cursor = max(cursor, end + 2)
        holes.update(range(cursor, high + 1, 2))
    return {c for c in holes if (c - m) % 3 == 0}


def internal_palette(b, r, q, threshold):
    require(2 <= threshold <= b and r >= 1, "size of saturated palette")
    if q == 0:
        require(r == 1, "monochromatic internal edges")
    elif q > 0:
        require(q >= 2 and all(q % k for k in range(2, isqrt(q) + 1)), "field prime")
        require(q < threshold and b <= q*q and r <= q + 1, "affine directions")
    else:
        require(q == -1 and r >= 2, "random internal colors")
        edges = tri(threshold)
        require(comb(b, threshold) * r * (r - 1) ** edges < r ** edges, "strict union bound")


def check_affine(row):
    m, c, a, b, r, q, *extra = row
    require(min(a, b) >= 2, "both anchor classes")
    if len(extra) == 1:
        h, = extra
        L = m - h - r
        require(1 <= h <= 4 and c == h + a*b + r and max(a, b) < L, "constant roles")
        require(all(L % x or L // x > b for x in range(1, a+1)), "divisor exclusion")
        threshold = (L + a - 1) // a
    else:
        ai, at, bt, threshold = extra
        require(ai in (0, 1, 3) and at in range(3) and bt in range(3), "ordered roles")

        def attach(mode, size):
            return size if mode == 2 else int(mode == 1 and size > 0)

        def ordinary(x, y):
            within = max(0, x-1) if ai == 3 else int(ai == 1 and x >= 2)
            return 1 + within + attach(at, x) + attach(bt, y) + x*y

        require(ordinary(a,b) + r == c and ordinary(a,threshold-1) + r < m, "ordered total")
        for x in range(a+1):
            difference = m - ordinary(x, threshold) - r
            step = x + (bt == 2)
            attained = (difference == 0 if step == 0 else
                        difference >= 0 and difference % step == 0 and difference // step <= b-threshold)
            require(not attained, "ordered spectrum")
    internal_palette(b, r, q, threshold)


def check_graph(row):
    m, c, a, b, d, code = row
    require(min(a,b,d,code) >= 0 and code < 3**9, "finite graph parameters")
    modes = [(code // 3**j) % 3 for j in range(9)]

    def palette(x, y, z):
        counts = (tri(x), x, tri(y), y, tri(z), z, x*y, x*z, y*z)
        return 1 + sum(v if mode == 2 else int(mode == 1 and v > 0)
                       for mode, v in zip(modes, counts))

    require(palette(a, b, d) == c, "finite total")
    require(all(palette(x, y, z) != m for x in range(a+1)
                for y in range(b+1) for z in range(d+1)), "finite subset spectrum")
    return (a+1)*(b+1)*(d+1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path, nargs="?", default=Path(__file__).with_name("witnesses.json"))
    parser.add_argument("--first", type=int, default=1565)
    parser.add_argument("--last", type=int, default=1587)
    args = parser.parse_args()
    require(1565 <= args.first <= args.last, "target range")
    raw = args.witnesses.read_bytes()
    data = json.loads(raw)
    remaining = {(m,c) for m in range(args.first, args.last+1) for c in exceptions(m)}
    counts = Counter()
    assignments = 0
    for kind, check in (("affine", check_affine), ("graphs", check_graph)):
        for row in data[kind]:
            pos = tuple(row[:2])
            require(pos in remaining, "duplicate or extraneous witness " + str(pos))
            assignments += check(row) or 0
            remaining.remove(pos)
            counts[kind] += 1
    require(not remaining, "uncovered cases " + str(sorted(remaining)[:8]))
    print(json.dumps(dict(first=args.first, last=args.last, counts=counts,
                          graph_prefixes=assignments, missing=0,
                          witness_sha256=hashlib.sha256(raw).hexdigest()), sort_keys=True))


if __name__ == "__main__":
    main()
