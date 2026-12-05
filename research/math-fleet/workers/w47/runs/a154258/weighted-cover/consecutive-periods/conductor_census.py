"""Exclude full progression covers with prescribed Fibonacci state period.

The bulk pass uses the existing complete three-hit catalogue. The exceptional
pass below uses only integer arithmetic and its own larger Fibonacci sample.
All bit-mask operations are on sets of distinct integer shifts.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import defaultdict
from functools import cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json

HEIGHT = 9_000_000_000_000_000_000
TRIAL_LIMIT = 1_000_000
SMALL = (3, 5, 7)


def sequence(n):
    fib = [0, 1]
    for _ in range(2, n + 1):
        fib.append(fib[-1] + fib[-2])
    return fib


def samples(side, enlarged=False):
    fib = sequence(100)[2:]
    values = {a + b * b for a in fib for b in fib
              if (a | b) & 1 and (a + b * b) % 2 != side
              and (enlarged or a + b * b <= HEIGHT)}
    assert len(values) == (4323 if enlarged else (1813, 1853)[side])
    return sorted(values)


def distinct_masks(values, prime):
    classes = defaultdict(int)
    for i, value in enumerate(values):
        classes[value % prime] |= 1 << i
    return sorted(classes.values(), key=int.bit_count, reverse=True)


@cache
def divisors(n):
    return sorted({d for j in range(1, isqrt(n) + 1) if n % j == 0
                   for d in (j, n // j)})


def normalized_weight(n):
    weight = n % 2
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            weight += 1 if p == 2 else (p - 1) // 2
        p = 3 if p == 2 else p + 2
    if n > 1:
        weight += 1 if n == 2 else (n - 1) // 2
    return weight


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((limit - p * p) // p + 1)
    return [i for i in range(2, limit + 1) if flags[i]]


def strip(value, divisor):
    """Remove all prime powers of value at primes dividing divisor."""
    while (common := gcd(value, divisor)) > 1:
        value //= common
    return value


def power_table(base, maximum):
    powers = [1]
    while powers[-1] <= maximum:
        powers.append(powers[-1] * base)
    return powers


def pieces_of(value, period, fib):
    pieces = []
    for d in divisors(period):
        if value == 1:
            break
        part = gcd(value, fib[d])
        if part > 1:
            pieces.append(part)
            value //= part
    if value > 1:
        pieces.append(value)
    return pieces


class FirstPass:
    def __init__(self, side, raw, limit):
        values = samples(side)
        self.size = len(values)
        self.catalogue = {int(p): int(t) for p, cap, t in raw if int(t) <= limit}
        self.pools = defaultdict(list)
        for p, t in self.catalogue.items():
            for d in range(t, limit + 1, t):
                self.pools[d].append(p)

        masks = {p: distinct_masks(values, p) for p in self.catalogue}
        all_live = (1 << self.size) - 1
        self.fixed = defaultdict(list)
        for choices in product(*[[0] + masks[p] for p in SMALL]):
            presence = tuple(bool(c) for c in choices)
            live = all_live
            for choice in choices:
                live &= ~choice
            peaks = {}
            for p, classes in masks.items():
                if p in SMALL:
                    continue
                peak = 2
                for full in classes:
                    if full.bit_count() <= peak:
                        break
                    peak = max(peak, (full & live).bit_count())
                peaks[p] = peak
            self.fixed[presence].append((live.bit_count(), peaks))

    def classify(self, period, state_gcd, fib, primes, large_powers, wildcards):
        pool = self.pools[period]
        presence = tuple(p in pool for p in SMALL)
        row_slacks = [count - sum(peaks[p] for p in pool if p not in SMALL)
                      for count, peaks in self.fixed[presence]]
        minimum = min(row_slacks) - wildcards
        remainder = strip(state_gcd, 2)
        for p in pool:
            assert remainder % p == 0
            remainder = strip(remainder, p)

        # If p can hit at most two of n shifts, n <= 2p by pigeonhole.
        base = (self.size + 1) // 2
        powers = power_table(base, remainder)
        slots = bisect_right(powers, remainder) - 1
        if 2 * slots >= minimum:
            slots = sum(bisect_right(powers, piece) - 1
                        for piece in pieces_of(remainder, period, fib))
        if 2 * slots < minimum:
            return "three-hit capacity", minimum, slots

        extras = 0
        for p in primes:
            if remainder % p == 0:
                remainder = strip(remainder, p)
                extras += 1
        large = sum(bisect_right(large_powers, piece) - 1
                    for piece in pieces_of(remainder, period, fib))
        slots = extras + large
        if 2 * slots < minimum:
            return "trial-refined capacity", minimum, slots
        return "wide", minimum, slots


def bulk(period_table, limit=10000, wildcards=0):
    table = json.loads(Path(period_table).read_text())
    fib = sequence(limit + 1)
    primes = sieve(TRIAL_LIMIT)
    large_powers = power_table(TRIAL_LIMIT + 1, fib[-1])
    sides = [FirstPass(0, table["even_input"], limit),
             FirstPass(1, table["odd_input"], limit)]
    result = []
    for period in range(2, limit + 1, 2):
        if normalized_weight(period // gcd(period, 6)) <= 11 or 10080 % period == 0:
            continue
        state_gcd = gcd(fib[period], fib[period + 1] - 1)
        outcomes = [s.classify(period, state_gcd, fib, primes, large_powers, wildcards)
                    for s in sides]
        result.append((period, outcomes))
    return result


def collision_edges(values, moduli):
    """Return (i,j,gcd(M,x_i-x_j)) only for nontrivial gcds.

    Every difference is represented exactly once. A product tree skips entire
    blocks coprime to M. The gcd passed down a branch has the same common
    prime divisors with each leaf as M does.
    """
    modulus = 1
    for item in moduli:
        modulus = modulus // gcd(modulus, item) * item
    # One large modular product first makes all subsequent tree gcds small.
    product_modulo = 1
    pending = []
    for i, value in enumerate(values):
        for j in range(i):
            pending.append(value - values[j])
            if len(pending) == 256:
                product_modulo = product_modulo * (prod(pending) % modulus) % modulus
                pending.clear()
    if pending:
        product_modulo = product_modulo * (prod(pending) % modulus) % modulus
    modulus = gcd(modulus, product_modulo)
    result = []
    pairs = []
    values_in_block = []

    def flush():
        if not pairs:
            return
        levels = [values_in_block[:]]
        while len(levels[-1]) > 1:
            prev = levels[-1]
            levels.append([prod(prev[i:i+2]) for i in range(0, len(prev), 2)])

        def descend(level, position, bound):
            shared = gcd(levels[level][position], bound)
            if shared == 1:
                return
            if level == 0:
                i, j = pairs[position]
                result.append((i, j, shared))
                return
            descend(level - 1, 2 * position, shared)
            if 2 * position + 1 < len(levels[level - 1]):
                descend(level - 1, 2 * position + 1, shared)

        descend(len(levels) - 1, 0, modulus)
        pairs.clear()
        values_in_block.clear()

    for i, value in enumerate(values):
        for j in range(i):
            pairs.append((i, j))
            values_in_block.append(value - values[j])
            if len(pairs) == 256:
                flush()
    flush()
    return result


def split_support(remainder, edges):
    """Group prime divisors having the same set of colliding shift pairs."""
    groups = [remainder] if remainder > 1 else []
    for shared in sorted({value for _, _, value in edges}):
        new_groups = []
        for group in groups:
            coprime = strip(group, shared)
            common = group // coprime
            if coprime > 1:
                new_groups.append(coprime)
            if common > 1:
                new_groups.append(common)
        groups = new_groups
    assert prod(groups) == remainder
    return groups


def grouped_rows(values, small_primes, remainder, edges, period, fib, powers):
    rows = [tuple(mask for mask in distinct_masks(values, p) if mask.bit_count() >= 2)
            for p in small_primes if p != 2]
    free = 0
    report = []
    for group in split_support(remainder, edges):
        support = [(i, j, d) for i, j, d in edges if gcd(d, group) > 1]
        if not support:
            free += sum(bisect_right(powers, piece) - 1
                        for piece in pieces_of(group, period, fib))
            continue
        parent = list(range(len(values)))

        def representative(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        common = group
        for i, j, d in support:
            common = gcd(common, d)
            parent[representative(i)] = representative(j)
        # Each p|group divides all retained pair differences. Its equality
        # classes on the sample are exactly the components of this graph.
        assert common > 1
        components = defaultdict(int)
        for i in range(len(values)):
            components[representative(i)] |= 1 << i
        multiple = tuple(mask for mask in components.values() if mask.bit_count() >= 2)
        copies = bisect_right(powers, common) - 1
        assert copies >= 1
        rows.extend([multiple] * copies)
        report.append([str(group), str(common), copies, max(m.bit_count() for m in multiple)])
    return rows, free, report


def exact_cover(size, rows, free):
    """True admits the relaxation. False excludes every original assignment."""
    nodes = 0
    cuts = 0

    def visit(live, remaining, singletons):
        nonlocal nodes, cuts
        nodes += 1
        count = live.bit_count()
        if count <= singletons:
            return True
        total = singletons
        pivot = None
        best = 0
        next_rows = []
        for row in remaining:
            options = [(mask & live) for mask in row]
            options = [mask for mask in options if mask.bit_count() >= 2]
            peak = max((mask.bit_count() for mask in options), default=1)
            total += peak
            if peak == 1:
                singletons += 1
                continue
            if peak > best:
                best = peak
                pivot = len(next_rows)
                choices = options
            next_rows.append(row)
        if count <= singletons:
            return True
        if total < count:
            cuts += 1
            return False
        assert pivot is not None
        next_rows.pop(pivot)
        need = max(1, count - (total - best))
        for option in sorted(choices, key=int.bit_count, reverse=True):
            if option.bit_count() < need:
                break
            if visit(live ^ option, next_rows, singletons):
                return True
        # All original residues covering at most one live point are dominated
        # by an arbitrary extra singleton, including the empty residue.
        return need <= 1 and visit(live, next_rows, singletons + 1)

    feasible = visit((1 << size) - 1, rows, free)
    return {"relaxed_cover": feasible, "nodes": nodes, "capacity_cuts": cuts}


def wide(periods, wildcards=0, clipped=False):
    fib = sequence(max(periods) + 1)
    primes = sieve(TRIAL_LIMIT)
    powers = power_table(TRIAL_LIMIT + 1, fib[-1])
    supports = {}
    for d in periods:
        remainder = gcd(fib[d], fib[d + 1] - 1)
        small = [p for p in primes if remainder % p == 0]
        for p in small:
            remainder = strip(remainder, p)
        supports[d] = small, remainder
    for side in (0, 1):
        values = samples(side, enlarged=not clipped)
        edges = collision_edges(values, [r for _, r in supports.values()])
        for d, (small, remainder) in supports.items():
            rows, free, groups = grouped_rows(values, small, remainder, edges, d, fib, powers)
            result = exact_cover(len(values), rows, free + wildcards)
            yield {"period": d, "parity": side, "shifts": len(values),
                   "largest_shift": str(values[-1]), "trial_primes": small,
                   "cofactor": str(remainder), "collision_groups": groups,
                   "singleton_allowance": free, "extra_wildcards": wildcards, **result}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("period_table", type=Path)
    parser.add_argument("--limit", type=int, default=10000)
    parser.add_argument("--wide-only", type=int, nargs="+")
    parser.add_argument("--bulk-only", action="store_true")
    parser.add_argument("--wildcards", type=int, default=0)
    parser.add_argument("--clipped", action="store_true",
                        help="Use only admissible shifts of size at most 9e18 in the direct pass.")
    options = parser.parse_args()
    if options.wildcards < 0:
        parser.error("The number of wildcards must be nonnegative.")
    if options.wide_only:
        periods = sorted(set(options.wide_only))
    else:
        initial = bulk(options.period_table, options.limit, options.wildcards)
        print(json.dumps({"bulk": initial}), flush=True)
        periods = [d for d, sides in initial if any(s[0] == "wide" for s in sides)]
    if not options.bulk_only and periods:
        for result in wide(periods, options.wildcards, options.clipped):
            print(json.dumps(result), flush=True)
            if result["relaxed_cover"]:
                raise RuntimeError("Unresolved cover relaxation")
