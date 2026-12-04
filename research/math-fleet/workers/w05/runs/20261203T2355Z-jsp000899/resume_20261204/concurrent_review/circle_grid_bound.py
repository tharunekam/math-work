"""Finite-field certificate for the populated-circle bound.

Run python3 circle_grid_bound.py.  All searches use Python integer arithmetic.
"""
import json
from collections import Counter
from math import isqrt


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def split_prime(order):
    k = (100_000 + order - 1) // order
    while not prime(k * order + 1):
        k += 1
    return k * order + 1


def exact_root(order, p):
    divisors = [k for k in range(1, order) if order % k == 0]
    for base in range(2, p):
        w = pow(base, (p - 1) // order, p)
        if pow(w, order, p) == 1 and all(pow(w, k, p) != 1 for k in divisors):
            return w
    raise RuntimeError("No primitive root of the stated order")


def check_circle(q):
    order = 2*q
    p = split_prime(order)
    w = exact_root(order, p)
    powers = [pow(w, j, p) for j in range(order)]
    trace = [(powers[j] + powers[-j]) % p for j in range(order)]
    chords = {(2 - trace[2*j]) % p for j in range(1, q//2 + 1)}
    assert len(chords) == q//2
    inverse_two = (p + 1) // 2
    square_root = {s*s % p: s for s in range((p + 1)//2)}
    maxima = []
    for parity in (0, 1):
        projections = {trace[j] for j in range(parity, order, 2)}
        counts = Counter()
        for t in projections:
            for c in chords:
                disc = (t*t - 4*(1-c)) % p
                if disc not in square_root:
                    continue
                s = square_root[disc]
                for r in {(t+s)*inverse_two % p, (t-s)*inverse_two % p} - {0, 1, p - 1}:
                    counts[r] += 1
        maxima.append(max(counts.values(), default=0))
    return {"q": q, "p": p, "w": w, "maxima_by_axis_parity": maxima}


def main():
    rows = [check_circle(q) for q in range(3, 72)]
    exceptions = []
    cases = [0, 0]
    least_margins = [None, None]
    # eps = 0 uses the antipodal bound and an even grid order.
    # eps = 1 allows arbitrary circle samples.
    for eps in (0, 1):
        for d in range(6, 36):
            cap = 2*d + eps
            for k in range(2*cap//3 + 1, cap + 1):
                for q in range(k, cap + 1):
                    if eps == 0 and q % 2:
                        continue
                    upper = max(rows[q-3]["maxima_by_axis_parity"])
                    lower = q//2 + (k+1)//2 - d
                    margin = lower - upper
                    cases[eps] += 1
                    if least_margins[eps] is None or margin < least_margins[eps]:
                        least_margins[eps] = margin
                    if margin <= 0:
                        exceptions.append([eps, d, k, q, lower, upper])
    result = {"rows": rows, "case_counts": cases, "least_margins": least_margins,
              "exceptions": exceptions}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
