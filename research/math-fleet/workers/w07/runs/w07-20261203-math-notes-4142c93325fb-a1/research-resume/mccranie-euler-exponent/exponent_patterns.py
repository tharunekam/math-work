"""Exact necessary logarithmic profile tests for unbounded e=9 solutions."""
from itertools import combinations, product
from math import gcd


def add(*forms):
    return tuple(map(sum, zip(*forms)))


def scale(c, f):
    return tuple(c * v for v in f)


def feasible_pattern(a, b, order):
    # Linear forms A*x+B*y+C, x=log_q p, y=log_q r in a limit.
    x = (1, 0, 0)
    y = (0, 1, 0)
    unit = (0, 0, 1)
    zero = (0, 0, 0)
    t = x if order == "middle" else unit
    u = [x, y, unit]
    c = [a, b, 9]
    U = add(*(scale(i, j) for i, j in zip(c, u)))
    # Each clause requires at least one form to take a nonnegative value.
    clauses = [[x], [add((0, 0, 2), scale(-1, x))],
               [add(y, scale(-1, x))], [add(y, scale(-1, unit))],
               [add((0, 0, 1), t, x, scale(-1, y))],
               [add(unit, scale(-1, x)) if order == "middle" else add(x, scale(-1, unit))]]
    # Each exact component identity bounds s^c by 2(k+1) n/s^c.
    for i in range(3):
        clauses.append([add(t, U, scale(-2 * c[i], u[i]))])
    # Omitted (0), saturated (1), exact (2). The rational target
    # is separated from every profile by >= 1/(k*displayed denominator).
    for profile in product(range(3), repeat=3):
        denominator = add(zero, *(zero if state == 0 else scale(1 if state == 1 else c[i], u[i])
                                  for i, state in enumerate(profile)))
        exponents = [U]
        for i, state in enumerate(profile):
            if state < 2:
                exponents.append(scale(1 if state == 0 else c[i] + 1, u[i]))
        clause = [add(t, denominator, scale(-1, exponent)) for exponent in exponents]
        if any(f[0] == f[1] == 0 and f[2] >= 0 for f in clause):
            continue
        clauses.append(clause)
    # The closed bounded set is a finite union of polygons. A nonempty
    # polygon, segment, or point has a vertex on two nonparallel lines.
    lines = set()
    for clause in clauses:
        for A, B, C in clause:
            g = gcd(gcd(abs(A), abs(B)), abs(C))
            if g and (A or B):
                sign = 1 if A > 0 or (A == 0 and B > 0) else -1
                lines.add((A // g * sign, B // g * sign, C // g * sign))
    for (A, B, C), (D, E, F) in combinations(lines, 2):
        z = A * E - D * B
        if not z:
            continue
        xx, yy = B * F - E * C, C * D - F * A
        if z < 0:
            z, xx, yy = -z, -xx, -yy
        if all(any(i * xx + j * yy + k * z >= 0 for i, j, k in clause) for clause in clauses):
            return xx, yy, z
    return None


if __name__ == "__main__":
    for order in ("middle", "smallest"):
        rows = []
        for a, b in product(range(2, 17, 2), repeat=2):
            if order == "middle" and a == 2:
                continue
            witness = feasible_pattern(a, b, order)
            if witness:
                rows.append((a, b, witness))
        print(order, rows)
