"""Verify the simultaneous dyadic windows and the allocation of known prime components."""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import prod
import json
import sys

from verify_cyclotomic_suppliers import CENTRES, COMMON, EXTRAS, groups
from verify_joint_costs import GRID, LIMIT, SCALE, TAIL, powers


def frontier(points):
    """Retain the minimum exponent at each gap, then remove dominated points."""
    result = []
    best = LIMIT + 1
    for gap, exponent in sorted(set(points)):
        if exponent < best:
            result.append((gap, exponent))
            best = exponent
    return result


def valuation(p):
    n = p + 1
    v = 0
    while n % 53 == 0:
        n //= 53
        v += 1
    return v


class Mantissas:
    def __init__(self):
        self.rows = sorted((lo, hi, t) for t, lo, hi in powers())
        self.keys = [lo for lo, _, _ in self.rows]
        self.width = max(hi-lo for lo, hi, _ in self.rows)

    def window(self, center, room, kind, mint):
        even_repeat = kind == 4
        lower = center if even_repeat else center / TAIL
        ratio = center if kind == 5 else center * TAIL
        upper = ratio * room
        points = []
        assert Fraction(1, 4) < lower <= upper < 4
        for multiplier in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4)):
            left, right, vmax = lower*multiplier, upper*multiplier, ratio*multiplier
            begin = bisect_left(self.keys, left.numerator*GRID//left.denominator - self.width)
            end = bisect_right(self.keys, right.numerator*GRID//right.denominator)
            for lo, hi, t in self.rows[begin:end]:
                if t < mint:
                    continue
                if hi*left.denominator < GRID*left.numerator or lo*right.denominator > GRID*right.numerator:
                    continue
                strict = even_repeat and lo*left.denominator <= GRID*left.numerator
                ambiguous = lo*left.denominator < GRID*left.numerator or hi*right.denominator > GRID*right.numerator
                denominator = GRID*vmax.numerator
                lowgap = max(0, (lo*vmax.denominator-denominator)*SCALE//denominator)
                highgap = max(0, (hi*vmax.denominator-denominator)*SCALE//denominator)
                if strict or ambiguous or lowgap != highgap:
                    raw = 53**t
                    y = Fraction(raw, 1 << (raw.bit_length()-1))
                    if y < left or y > right or (even_repeat and y == left):
                        continue
                    lowgap = int(max(0, (y/vmax-1)*SCALE))
                points.append((lowgap, t))
        return frontier(points)


def options(mantissas, components, room, powers_only):
    result = []
    for mask in range(1 << len(components)):
        primes = [p for bit, group in enumerate(components) if mask >> bit & 1 for p in group]
        weight = prod((Fraction(p+1,p) for p in primes), start=Fraction(1))
        mint = sum(valuation(p) for p in primes)
        centers = [*CENTRES, Fraction(1)] + ([Fraction(1)] if powers_only else [])
        result.append([mantissas.window(weight*c, room, idx, max(1, mint) if idx == 5 else mint)
                       for idx,c in enumerate(centers)])
    return result


def classify(components, opts, cap, rank, three, additional=4):
    used = 0
    if three:
        i = next(i for i, group in enumerate(components) if 13 in group)
        if set(components[i]) != {7, 13}:
            return None
        used = 1 << i
    states = {used: [(0, 0)]}

    def append(category):
        dest = {}
        for previous, points in states.items():
            for mask, by_type in enumerate(opts):
                if mask & previous:
                    continue
                joined = [(g+h,t+v) for g,t in points for h,v in by_type[category]
                          if g+h <= cap and t+v <= LIMIT]
                if joined:
                    dest.setdefault(previous|mask, []).extend(joined)
        return {mask: frontier(points) for mask,points in dest.items()}

    # Enumerate each nonempty squarefree support once. A distinguished bit
    # represents 3 when present. Its singleton fiber was accounted for above.
    for support in range(1, 1 << rank):
        if three and support == 1:
            continue
        category = (2 if three and support & 1 else 0) + support.bit_count() % 2
        states = append(category)
    minima = []
    while states:
        minima.append(min(t for points in states.values() for _,t in points))
        states = append(additional)
    return minima


def main():
    powers_only = sys.argv[1:] == ['--prime-powers']
    if sys.argv[1:] and not powers_only:
        raise SystemExit('Accepted option: --prime-powers')
    m = Mantissas()
    refined = [EXTRAS[1]|{107773}, EXTRAS[1]|{131071}, EXTRAS[2]|{131071},
               EXTRAS[2]|{430783}, EXTRAS[2]|{524287}, EXTRAS[3]|{53887}]
    out = []
    for i, extra in enumerate(EXTRAS if powers_only else [*EXTRAS, *refined]):
        core = COMMON | extra
        comp = groups(core)
        room = 2/prod(Fraction(p+1,p) for p in core)
        opts = options(m, comp, room, powers_only)
        cap = int((room-1)*SCALE)
        if powers_only:
            out.append(dict(extra=sorted(extra), minima=classify(comp, opts, cap, 1, False, 5)))
            continue
        for three in ([False, True] if i < 4 else [True]):
            rows = [classify(comp, opts, cap, r, three) for r in (2,3,4)]
            out.append(dict(extra=sorted(extra), three=three, minima=rows))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
