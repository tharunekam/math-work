"""Scalar arithmetic companion to the proof of MO 121687.

Usage: python3 verify.py path/to/mo-121687.lean
Python 3.9+, standard library. Do not use -O (checks use assertions).
Reads only rectangle and schedule literals from the Lean file.
"""
import argparse
import re
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, lcm, prod
from pathlib import Path


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def comps(total, variables):
    if variables == 1:
        yield (total,)
        return
    for i in range(total + 1):
        for v in comps(total - i, variables - 1):
            yield (i,) + v


def ordered_coefficient(powers, degree):
    remaining = 0
    ways = 1
    for power, wanted in zip(reversed(powers), reversed(degree)):
        remaining += power
        ways *= choose(remaining, wanted)
        remaining -= wanted
    return ways


def small_dimensions():
    for n in (3, 4):
        r = 2*n - 2
        exponents = Counter()
        if n == 3:
            degree = n*r
            lhs = [(tuple(n*i for i in v), factorial(r)//prod(factorial(i) for i in v))
                   for v in comps(r, n)]
            scale = 1
        else:
            degree = r
            lhs = [(v, factorial(r)//prod(factorial(i) for i in v)) for v in comps(r, n)]
            scale = lcm(*(comb(n, (r-2*s) % n) for s in range(n)))
        for flags in product(range(2), repeat=n):
            s = sum(flags)
            if n == 3:
                exponents[tuple(r-2*s+2*n*i for i in flags)] += 1
            else:
                if s == n:
                    flags, s = (0,)*n, 0
                q, b = divmod(r-2*s, n)
                for labels in combinations(range(n), b):
                    exponents[tuple(q+2*flags[i]+(i in labels) for i in range(n))] += scale//comb(n, b)
        gaps = []
        for degree_vector in comps(degree, n):
            left = sum(weight*ordered_coefficient(v, degree_vector) for v, weight in lhs)
            right = sum(weight*ordered_coefficient(v, degree_vector) for v, weight in exponents.items())
            gaps.append(2**n*scale*left-n**r*right)
        assert min(gaps) == 0
        assert (len(gaps), gaps.count(0)) == ((91, 3) if n == 3 else (84, 4))
        print(f"n={n}: {len(gaps)} coefficients, {gaps.count(0)} zero")


def three_levels():
    total = 0
    for n in range(5, 40):
        r = 2*n-2
        D = lcm(*(comb(n, (r-2*s) % n) for s in range(n)))
        w = Counter()
        for s in range(n):
            q, b = divmod(r-2*s, n)
            factor = (1+(s == 0)) * (D//comb(n, b))
            for i, j, h, l in product(range(2), repeat=4):
                w[q+2*i+h, q+2*j+l] += factor*choose(n-2, s-i-j)*choose(n-2, b-h-l)
        assert sum(w.values()) == 2**n*D
        for k in range(r+1):
            for j in range(r-k+1):
                left = (2**n*D*comb(r, k)*comb(r-k, j)*n**(r-k-j)
                        *(n-1)**j*(n-2)**k)
                right = n**r*sum(m*choose(r-i-h, k)*choose(r-i-k, j)
                                 for (i, h), m in w.items())
                assert left >= right, (n, k, j)
                total += 1
    assert total == 40250
    print(f"n=5..39: {total} three-level coefficients")


def all_gaps(g):
    """Array indexed by degree - 2, then number of doubled and single labels."""
    tables = []
    for d in range(2, 3*g+1):
        left, right = g*g*(g-1)**d, g**d
        bn = lambda length: choose(length, d)
        rows = []
        for u in range(g+1):
            row = []
            for v in range(g+1):
                L = 2*u+v
                old = ((g-u)*(g-v)*bn(L)+u*(g-v)*bn(L-2)
                       +(g-u)*v*bn(L-1)+u*v*bn(L-3))
                row.append(left*bn(L)-right*old)
            rows.append(row)
        tables.append(rows)
    return tables


def upper_mass(grid):
    """Minimum weight over every upper set in a rectangular integer grid."""
    previous = [0]*(len(grid[0])+1)
    for row in grid:
        current = [0]*len(previous)
        best = current[-1] = previous[-1]
        suffix = 0
        for j in reversed(range(len(row))):
            suffix += row[j]
            best = min(best, previous[j])
            current[j] = suffix + best
        previous = current
    return min(previous)


def reference(g, density):
    """Least of the two endpoint ratios, normalized to integer weights."""
    w = [Fraction(1)]
    N = 229
    for i in range(g):
        infinity = density / (1-density)
        at_N = (N*density-i) / (N*(1-density)-(g-i-1))
        w.append(w[-1]*Fraction(g-i, i+1)*min(infinity, at_N))
    den = lcm(*(z.denominator for z in w))
    return [int(z*den) for z in w]


def infinite_reference(g, tables):
    N = 229
    ref = []
    for K, m in [(114, 229), (650, 3893)]:
        rw = reference(g, Fraction(K, m))
        assert min(rw) > 0
        for i in range(g):
            A, B = (i+1)*rw[i+1], (g-i)*rw[i]
            assert A*m <= (A+B)*K
            assert (A*N+B*i)*m <= (A+B)*K*N + A*(g-i-1)*m
        ref.append(rw)
    wu, wv = ref
    for rows in tables:
        assert upper_mass([[x*wu[u]*wv[v] for v, x in enumerate(row)]
                           for u, row in enumerate(rows)]) == 0


def scalar_bounds():
    assert Fraction(39, 40)**78 >= Fraction(441, 3200)
    assert Fraction(39, 40)**80 >= Fraction(13, 100)
    assert Fraction(14, 15)**30 >= (1+Fraction(2, 229))/8
    dense_count = 0
    for g in range(2, 40):
        p = Fraction(g-1, g)
        if g >= 15:
            P = p**(2*g)
            A = P*(2+2/p)
            B = 1-P*(1+2/p)
            assert A >= Fraction(13, 25) and Fraction(1, 2) <= B <= Fraction(61, 100)
        for d in range(2, 2*g+1):
            a = g*p**d-g+d
            assert 17*comb(d, 2) <= a*(17+31*(g-1))
            dense_count += 1
    print(f"{dense_count} dense slope inequalities and all scalar anchors")


@dataclass(frozen=True)
class Record:
    g: int
    cap_u: int
    cap_v: int
    a: int
    c: int
    height: int
    width: int
    us: tuple
    vs: tuple


def masses(first, code, size):
    if first == 0:
        assert code == 0
        return ()
    data = iter(code.to_bytes((code.bit_length()+7)//8, "little"))

    def read():
        b = next(data)
        return b if b < 128 else (b-128) + 128*next(data)

    result = [first]
    for _ in range(1, size):
        p, q = read(), read()
        assert min(p, q) > 0
        new, rem = divmod(result[-1]*p, q)
        assert rem == 0
        result.append(new)
    assert list(data) == []
    return tuple(result)


def read_witness(source):
    records = {}
    for name, line in re.findall(r"^def (r\d{3}) := rectangle (.+)$", source, re.M):
        g, cu, cv, box, u0, ur, v0, vr = (int(x, 0) for x in line.split())
        a, c, h, w = box%64, (box>>6)%64, (box>>12)%64, box>>18
        assert 0 < h <= g+1-a and 0 < w <= g+1-c
        assert (u0 == 0) == (v0 == 0) and name not in records
        records[name] = Record(g, cu, cv, a, c, h, w, masses(u0, ur, h), masses(v0, vr, w))
    group_block = source.split("def recordsFor :", 1)[1].split("def recordAt", 1)[0]
    groups = {int(g): names.split(",") for g, names in
              re.findall(r"\| (\d+) => #\[([^\]]+)\]", group_block)}
    schedule = {int(g): [int(x, 0) for x in entries.split(",") if x]
                for g, entries in re.findall(r"def packed(\d+) : Array ℕ := #\[([^\]]*)\]", source)}
    assert len(records) == 439 and set(records) == {nm for names in groups.values() for nm in names}
    return records, groups, schedule


def check_rectangles(g, tables, records):
    caps = {(r.cap_u, r.cap_v) for r in records}
    for (cu, cv) in caps:
        for rows in tables:
            assert all(x >= 0 for u, row in enumerate(rows) for v, x in enumerate(row)
                       if u > cu or v > cv)
    for r in records:
        for d, rows in enumerate(tables, 2):
            core = [row[r.c:r.c+r.width] for row in rows[r.a:r.a+r.height]]
            if r.us:
                weighted = [[x*r.us[i]*r.vs[j] for j, x in enumerate(row)]
                            for i, row in enumerate(core)]
                assert upper_mass(weighted) == 0, (r, d)
            else:
                assert all(min(row) >= 0 for row in core), (r, d)


def check_slice(n, s, g, offset, weights):
    actual = [choose(s, i)*choose(n-s, g-i) for i in range(offset, offset+len(weights))]
    assert all(actual[i]*weights[i+1] <= actual[i+1]*weights[i]
               for i in range(len(weights)-1))


def finite_cover(g, records, groups, schedule):
    by_k = defaultdict(list)
    for n in range(5, 229):
        if g > n or (n < 40 and g > n-2):
            continue
        if g >= 15 and n >= 40 and 8*n*(g-1)**(2*g) >= (n+2)*g**(2*g):
            continue
        for s in range(n):
            if (2*n-2-2*s)//n == 0 and 34*(s-1) < 31*(n-1):
                by_k[n-s].append(n)
    tuples = segments = 0
    used = set()
    for k, dimensions in by_k.items():
        assert dimensions == list(range(dimensions[0], dimensions[-1]+1))
        lo = dimensions[0]
        code = schedule[g][k]
        while lo <= dimensions[-1]:
            code, digit = divmod(code, 8192)
            assert digit > 0
            idx, hi = divmod(digit-1, 256)
            assert lo <= hi <= dimensions[-1]
            name = groups[g][idx]
            r = records[name]
            assert r.g == g
            used.add(name)
            for n in range(lo, hi+1):
                for total, lower, width, cap, weights in [
                    (n-k, r.a, r.height, r.cap_u, r.us),
                    (2*k-2, r.c, r.width, r.cap_v, r.vs)]:
                    least = max(0, g-(n-total))
                    greatest = min(g, total)
                    assert lower <= least
                    assert greatest < lower+width or cap < lower+width
                    if weights:
                        check_slice(n, total, g, lower, weights)
                tuples += 1
            segments += 1
            lo = hi+1
        assert code == 0
    return tuples, segments, used


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_file", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("run without -O so that arithmetic assertions are active")
    records, groups, schedule = read_witness(args.lean_file.read_text(encoding="utf-8"))
    small_dimensions()
    three_levels()
    scalar_bounds()
    segments = tuples = 0
    used = set()
    for g in range(2, 40):
        rows = [records[nm] for nm in groups.get(g, [])]
        if rows or g < 15:
            tables = all_gaps(g)
            check_rectangles(g, tables, rows)
            if g < 15:
                infinite_reference(g, tables)
        t, s, group_used = finite_cover(g, records, groups, schedule)
        segments += s
        tuples += t
        used.update(group_used)
    assert used == set(records)
    pointwise = sum(not r.us for r in records.values())
    assert (len(used), pointwise, segments, tuples) == (439, 191, 5618, 165993)
    print("13 universal reference pairs, g=2..14")
    print(f"{len(used)} rectangles ({pointwise} pointwise), {segments} intervals, {tuples} parameter triples")


if __name__ == "__main__":
    main()
