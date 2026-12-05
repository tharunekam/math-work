"""Independently bound the combined 53-adic and abundancy costs for four selected primes."""
from fractions import Fraction
from math import prod
import json

from verify_cyclotomic_suppliers import COMMON, EXTRAS, CENTRES, groups

LIMIT = 262144
SCALE = 10**12
BITS = 96
GRID = 2**BITS
WIDTH = 512
TAIL = Fraction(3932160, 3932159)


def normalized_bounds(x):
    """Adjacent dyadic grid points enclosing x/2^floor(log2 x)."""
    shift = x.bit_length() - 1
    den = 1 << shift
    return x * GRID // den, -(-x * GRID // den)


def powers():
    # Each composite enclosure multiplies independent exact giant and baby steps.
    babies = [normalized_bounds(53**j) for j in range(WIDTH)]
    stride = 53**WIDTH
    giant = 1
    for block in range(LIMIT//WIDTH + 1):
        a, b = normalized_bounds(giant)
        for digit, (c, d) in enumerate(babies):
            t = block * WIDTH + digit
            if t > LIMIT:
                return
            lo, hi = a*c//GRID, -(-b*d//GRID)
            if lo >= 2*GRID:
                lo, hi = lo//2, -(-hi//2)
            elif hi >= 2*GRID:
                lo, hi = normalized_bounds(53**t)
            yield t, lo, hi
        giant *= stride


def main():
    cases = []
    for extra in EXTRAS:
        core = COMMON | extra
        room = 2 / prod(Fraction(p+1,p) for p in core)
        windows = []
        for center in CENTRES:
            shift = 1 if center > 1 else 2
            c = shift * center
            windows.append((c/TAIL, c*TAIL*room, c*TAIL))
        # For nonsquarefree d of positive even support, 1 < R_d <= TAIL.
        windows.append((Fraction(1), TAIL*room, TAIL))
        cases.append(dict(room=room, exceptions=len(groups(core)), windows=windows,
                          scores=[None] * 5, witnesses=[None] * 5))
    for t, lo, hi in powers():
        raw = None
        for case in cases:
            for j, (left, right, max_ratio) in enumerate(case["windows"]):
                if j == 4 and t == 0:
                    continue
                if hi*left.denominator < GRID*left.numerator or lo*right.denominator > GRID*right.numerator:
                    continue
                # For the small number of possible hits, compute the exact rational window and cost.
                if raw is None:
                    raw = 53**t
                    dyadic = 1 << (raw.bit_length()-1)
                if raw*left.denominator < dyadic*left.numerator:
                    continue
                if raw*right.denominator > dyadic*right.numerator:
                    continue
                denominator = dyadic*max_ratio.numerator
                excess = max(0, raw*max_ratio.denominator-denominator)
                multiplier = 400 if j == 4 else 64
                cost = multiplier*t + SCALE*excess//denominator
                if case["scores"][j] is None or cost < case["scores"][j]:
                    case["scores"][j] = cost
                    case["witnesses"][j] = t
    rows = []
    for case in cases:
        scores = case["scores"]
        assert all(isinstance(x,int) for x in scores)
        room = case["room"] - 1
        cap = SCALE*room.numerator//room.denominator
        totals = []
        for counts in ([7,8,0,0], [3,4,4,4]):
            costs = sorted(s for s,n in zip(scores,counts) for _ in range(n))
            needed = sum(costs[:len(costs)-case["exceptions"]])
            assert needed > 64*LIMIT + cap
            totals.append((needed-cap)//64)
        count = case["exceptions"] + (400*LIMIT + cap)//scores[4]
        assert count <= 9
        rows.append(dict(exceptions=case["exceptions"], minimum_scores=scores,
                         minimizing_exponents=case["witnesses"], excess_capacity=cap,
                         implied_lower_floor=totals, even_nonsquarefree_upper=count))
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
