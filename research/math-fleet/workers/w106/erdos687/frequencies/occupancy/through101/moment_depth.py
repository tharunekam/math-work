"""Extremal empty mass on a finite integer support, in units of phase counts."""
import argparse
import csv
import json
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, prod
from pathlib import Path


def root_sets(height, degree):
    pairs, odd = divmod(degree, 2)
    for selected in combinations(range(1, height - pairs - odd + 1), pairs):
        roots = [r for i, s in enumerate(selected) for r in (s + i, s + i + 1)]
        yield tuple(roots) + ((height,) if odd else ())


@lru_cache(maxsize=2)
def evaluations(height, degree):
    candidates = []
    for roots in root_sets(height, degree):
        denominator = prod(roots)
        entries = tuple((k, prod(r - k for r in roots)) for k in range(1, height + 1) if k not in roots)
        assert all(v >= 0 for _, v in entries)
        candidates.append((roots, denominator, entries))
    return candidates


def best_bound(counts, degree):
    # The contribution of k=0 is identical for every polynomial.
    best = None
    for roots, den, entries in evaluations(len(counts) - 1, degree):
        num = sum(counts[k] * v for k, v in entries)
        if best is None or num * best[1] < best[0] * den:
            best = num, den, roots
    num, den, roots = best
    return Fraction(counts[0]) + Fraction(num, den), roots


def moment_totals(counts, degree):
    return [sum(comb(k, j) * counts[k] for k in range(j, len(counts)))
            for j in range(degree + 1)]


def extremizer(counts, roots):
    nodes = (0,) + roots
    extremal = [Fraction(0)] * len(counts)
    for t in nodes:
        others = [r for r in nodes if r != t]
        extremal[t] = Fraction(sum(n * prod(k-r for r in others) for k, n in enumerate(counts)),
                               prod(t-r for r in others))
    assert min(extremal) >= 0
    assert moment_totals(extremal, len(roots)) == moment_totals(counts, len(roots))
    return extremal


def integer_witness(counts, degree, target, optimum):
    if counts[0] >= target:
        return counts[:]
    if optimum[0] < target:
        return None
    deficit = target - counts[0]
    if all(counts[k] >= deficit * comb(degree + 1, k) for k in range(1, degree + 2, 2)):
        candidate = counts[:]
        for k in range(degree + 2):
            candidate[k] += (-1) ** k * comb(degree + 1, k) * deficit
        return candidate
    ratio = Fraction(deficit, optimum[0] - counts[0])
    totals = moment_totals(counts, degree)
    for fraction in (Fraction(1, 2), Fraction(1, 4), Fraction(3, 4), Fraction(1)):
        alpha = ratio + (1 - ratio) * fraction
        blended = [(1 - alpha) * a + alpha * b for a, b in zip(counts, optimum)]
        for rounding in (round, lambda x: x.numerator // x.denominator):
            candidate = [rounding(x) for x in blended]
            for k in reversed(range(degree + 1)):
                candidate[k] = totals[k] - sum(comb(j, k) * candidate[j] for j in range(k + 1, len(counts)))
            if min(candidate) >= 0 and candidate[0] >= target:
                assert moment_totals(candidate, degree) == totals
                return candidate
    return None


HERE = Path(__file__).resolve().parent
CERTIFICATES = HERE / "moment-depth-certificates.json"


def load_cases(frequencies):
    data = defaultdict(dict)
    sources = (frequencies / "occupancy" / "diagonal-occupancy.csv",
               frequencies / "occupancy" / "through101" / "diagonal-occupancy.csv")
    for path in sources:
        with path.open(newline="") as table:
            for row in csv.DictReader(table):
                x, k, n = (int(row[name]) for name in ("cutoff", "units", "starts"))
                data[x][k] = n
    for h, period in ((1, 1), (2, 2), (3, 6), (4, 6)):
        for a in range(period):
            k = sum(gcd(a + i, period) == 1 for i in range(h))
            data[h][k] = data[h].get(k, 0) + 1

    result = {}
    with (frequencies / "diagonal.csv").open(newline="") as table:
        for row in csv.DictReader(table):
            x, cutoff = int(row["x"]), int(row["X"])
            bins = data[cutoff]
            counts = [bins.get(k, 0) for k in range(max(bins) + 1)]
            total = int(row["P_X"])
            period = int(row["P_x"])
            target, remainder = divmod(total, period)
            assert remainder == 0 and sum(counts) == total
            assert counts[0] == int(row["E_X"])
            assert (counts[0] < target) == (row["strict"] == "1")
            if counts[0] < target:
                assert (x, cutoff) not in result
                result[x, cutoff] = counts, target
    assert len(result) == 27
    return result


def generate(cases):
    rows = []
    for (x, cutoff), (counts, target) in cases.items():
        height = len(counts) - 1
        left, right = 0, height
        while left < right:
            middle = (left + right) // 2
            if best_bound(counts, middle)[0] < target:
                right = middle
            else:
                left = middle + 1
        degree = left
        upper, roots = best_bound(counts, degree)
        lower, previous_roots = best_bound(counts, degree - 1)
        assert upper < target <= lower
        assert extremizer(counts, roots)[0] == upper
        worst_previous = extremizer(counts, previous_roots)
        assert worst_previous[0] == lower
        alternative = integer_witness(counts, degree - 1, target, worst_previous)
        if alternative is None:
            raise ValueError(f"No integer lower witness found for x={x}, X={cutoff}")
        rows.append({"x": x, "X": cutoff, "support_ceiling": height, "degree": degree,
                     "roots": list(roots), "upper_count_bound": str(upper),
                     "alternative_counts": [str(v) for v in alternative]})
    return rows


def verify(cases, rows):
    seen = set()
    for row in rows:
        key = row["x"], row["X"]
        assert key in cases and key not in seen
        seen.add(key)
        counts, target = cases[key]
        height, degree = row["support_ceiling"], row["degree"]
        roots = row["roots"]
        assert height == len(counts) - 1 and 1 <= degree <= height
        assert len(set(roots)) == len(roots) == degree
        assert all(1 <= r <= height for r in roots)

        # In the Newton expansion the coefficient of choose(k,j) is the
        # j-th forward difference at zero. Only moments through degree enter.
        denom = prod(roots)
        values = [prod(r - k for r in roots) for k in range(height + 1)]
        assert values[0] == denom and min(values) >= 0
        differences = values[:degree + 1]
        numerator = 0
        moments = moment_totals(counts, degree)
        for value in moments:
            numerator += value * differences[0]
            differences = [b - a for a, b in zip(differences, differences[1:])]
        bound = Fraction(numerator, denom)
        assert bound == Fraction(row["upper_count_bound"]) and bound < target

        alternative = list(map(int, row["alternative_counts"]))
        assert len(alternative) == height + 1 and min(alternative) >= 0
        assert moment_totals(alternative, degree - 1) == moments[:degree]
        assert alternative[0] >= target
    assert seen == set(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true",
                        help="search the extremal roots and emit the certificate JSON")
    args = parser.parse_args()
    cases = load_cases(HERE.parent.parent)
    if args.regenerate:
        rows = generate(cases)
        verify(cases, rows)
        print(json.dumps(rows, indent=2))
    else:
        rows = json.loads(CERTIFICATES.read_text())
        verify(cases, rows)
        savings = sum(r["degree"] < r["support_ceiling"] for r in rows)
        print(f"{len(rows)} exact degree certificates, {savings} below the support ceiling")


if __name__ == "__main__":
    main()
