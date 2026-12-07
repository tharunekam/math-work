"""Bound the limiting triangular-output fraction conditional on admissible input suffixes."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path

from verify_language import advance, transitions


def decimal_bound(ratio, digits, upper=False):
    unit = 10 ** digits
    n, d = ratio.numerator, ratio.denominator
    value = (n * unit + d - 1) // d if upper else n * unit // d
    return f"{value // unit}.{value % unit:0{digits}d}"


def compute(precision, mixing):
    matrix = transitions()
    base = [int(bool(s & 27)) for s in range(32)]
    base_mask = sum(b << s for s, b in enumerate(base))

    @lru_cache(None)
    def prepend(mask, digit):
        return sum(((mask >> matrix[s][digit]) & 1) << s for s in range(32))

    def vector(counts):
        answer = [0] * 32
        for mask, count in counts.items():
            for s in range(32):
                if mask >> s & 1:
                    answer[s] += count
        return answer

    accepted = base[:]
    lower = [0] * 32
    # On singular suffix y, h=(8y+1)/5^d. Each tuple retains the 32-bit acceptance map.
    singular = [(1, base_mask)]
    table = []
    boundary = []
    for d in range(precision):
        admitted, undecided = Counter(), Counter()
        children = []
        last_place = 8 * (1 << d)
        for h, mask in singular:
            for digit in range(10):
                lifted = h + last_place * digit
                unit = lifted % 5
                child_mask = prepend(mask, digit)
                if not unit:
                    children.append((lifted // 5, child_mask))
                    undecided[child_mask] += 1
                elif d % 2 == 0 and unit in (1, 4):
                    admitted[child_mask] += 1
        singular = children
        assert len(singular) == 1 << (d + 1)
        lower = [a+b for a,b in zip(advance(matrix, lower), vector(admitted))]
        upper = [a+b for a,b in zip(lower, vector(undecided))]
        accepted = advance(matrix, accepted)
        table.append({"digits": d+1, "all_accepted": accepted[31], "joint_accepted": upper[31],
                      "stable_joint": lower[31], "singular_joint": upper[31]-lower[31]})

    boundary = [[s, lo, hi-lo] for s,(lo,hi) in enumerate(zip(lower,upper))]
    numerator_lower, numerator_upper, denominator = lower, upper, accepted
    for _ in range(mixing):
        numerator_lower = advance(matrix, numerator_lower)
        numerator_upper = advance(matrix, numerator_upper)
        denominator = advance(matrix, denominator)
    lo = min(Fraction(numerator_lower[s], denominator[s]) for s in range(1,32))
    hi = max(Fraction(numerator_upper[s], denominator[s]) for s in range(1,32))
    return {"precision": precision, "every_length_at_least": precision + mixing,
            "uniform_lower": decimal_bound(lo, 19), "uniform_upper": decimal_bound(hi, 19, upper=True),
            "exact_endpoints": [[str(f.numerator), str(f.denominator)] for f in [lo,hi]],
            "table": table, "state_counts_at_precision": boundary, "reversed_masks": prepend.cache_info().currsize}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--precision", type=int, default=18)
    parser.add_argument("--mixing", type=int, default=140)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.precision < 1 or args.mixing < 0:
        parser.error("positive precision and nonnegative mixing required")
    result = compute(args.precision,args.mixing)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(result["uniform_lower"],result["uniform_upper"],result["every_length_at_least"])
