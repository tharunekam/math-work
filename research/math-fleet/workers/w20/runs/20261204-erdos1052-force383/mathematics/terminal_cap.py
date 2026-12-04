"""Exploratory terminal-charge knapsack; not a formal proof or checker receipt.

Input D is a proposed remaining odd-factor budget after separately accounting
for the binary seed. That reduction must be proved before any bound here can
be used in the target theorem. The finite part uses exact rational arithmetic.
"""
from fractions import Fraction
from functools import lru_cache
import json
from math import prod
import sys
import sympy


@lru_cache(maxsize=512)
def terminals(D, cutoff):
    rows = []
    for d in sympy.divisors(D):
        if d == 1:
            continue
        r = 2 * d - 1
        while r <= cutoff:
            if sympy.isprime(r):
                rows.append((int(r), int(d)))
            r = 2 * (r + 1) - 1
    return tuple(sorted(rows))


def pure_cap(lower, cutoff_exponent=32):
    value = Fraction(1)
    used = []
    for a in range(2, cutoff_exponent):
        r = 2**a - 1
        if r >= lower and sympy.isprime(r):
            value *= Fraction(r + 1, r - 1)
            used.append(r)
    # For all integer exponents a >= A, x_a=2/(2^a-2).
    # sum x_a <= 2/(2^(A-1)-1), and prod (1+x_a) <= 1/(1-sum x_a).
    # This is deliberately an upper estimate, not a floating approximation.
    A = max(cutoff_exponent, (lower + 1).bit_length() - 1)
    # A must not omit an exponent with 2^A-1 >= lower.
    while 2**A - 1 < lower:
        A += 1
    x = Fraction(2, 2 ** (A - 1) - 1)
    assert x < 1
    return value / (1 - x), used


def cap(D, lower, cutoff=10**7):
    assert D > 0 and D % 2 == 1 and lower > 3
    # Each table entry records maximum charge and its selected terminal roots
    # for precisely the consumed divisor e of D.
    states = {1: (Fraction(1), ())}
    rows = [(r, d) for r, d in terminals(D, cutoff) if r >= lower]
    for r, d in rows:
        factor = Fraction(r + 1, r - 1)
        for e, (old, selected) in list(states.items()):
            ed = e * d
            if D % ed:
                continue
            value = old * factor
            if value > states.get(ed, (Fraction(0), ()))[0]:
                states[ed] = value, selected + (r,)
    best_e, (best, selected) = max(states.items(), key=lambda item: item[1][0])
    k = sum(sympy.factorint(D).values())
    # At most k non-pure terminals exceed cutoff. Counting this many even when
    # tokens were already consumed is conservative and simplifies exploration.
    tail = Fraction(cutoff + 1, cutoff - 1) ** int(k)
    pure, pure_roots = pure_cap(lower)
    return best * tail * pure, {
        "D": int(D), "lower": lower, "cutoff": cutoff,
        "finite_best": str(best), "finite_best_divisor": int(best_e),
        "finite_best_roots": selected, "pure_roots": pure_roots,
        "tail_factor": str(tail), "pure_cap": str(pure),
        "candidate_count": len(rows), "states": len(states),
    }


if __name__ == "__main__":
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 3**3 * 31 * 127 * 281
    lower = int(sys.argv[2]) if len(sys.argv) > 2 else 681
    cutoff = int(sys.argv[3]) if len(sys.argv) > 3 else 10**7
    upper, info = cap(D, lower, cutoff)
    info.update(upper=str(upper), approximate_upper=float(upper),
                status="EXPLORATORY_ARITHMETIC_NOT_LEAN_VERIFIED")
    print(json.dumps(info, indent=2))
