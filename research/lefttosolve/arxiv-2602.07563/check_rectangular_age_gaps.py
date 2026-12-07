"""Compare the rectangular age-gap formula with the catalog recurrence, in Q(i)."""
import sympy as sp


def catalog_transform(k, m, n, mark):
    values = {(0, 0): sp.Integer(1)}
    for i in range(1, k + 1):
        columns = n - k + i
        for j in range(i):
            rows = m - j
            numerator = columns * values[i - 1, j]
            if j:
                numerator += (i - j + 1) * rows * mark * values[i, j - 1]
                numerator += rows * columns * values[i - 1, j - 1]
            values[i, j] = sp.cancel(numerator / (rows * columns - (i - j) * mark))
        values[i, i] = sp.cancel(values[i - 1, i - 1] + mark * values[i, i - 1] / columns)
    return values[k, k]


def age_gap_transform(k, m, n, u):
    h = sp.Rational(k, n - k)
    tau = sp.Rational(k, m)
    pair = tau * h
    v = (1 + h) * u
    y = sp.Symbol("y")
    future = sp.Poly(1, y, extension=sp.I)
    for s in range(1, k + 1):
        hazard = tau + pair * sp.Rational(s, k)
        rate = k + s * (h - hazard)
        drift = hazard - v
        assert drift != 0
        center = hazard / drift
        product = sp.Poly(y, y, extension=sp.I) * future
        shifted = product.shift(center)
        averaged = sum(coeff * (rate / (rate + degree * drift)) * y**degree
                       for (degree,), coeff in shifted.terms())
        future = sp.Poly(averaged, y, extension=sp.I).shift(-center)
    return future.eval(1)


def main():
    boards = [(2, 3, 5), (2, 6, 3), (3, 5, 7), (3, 7, 5),
              (4, 7, 9), (4, 9, 7), (5, 9, 11), (5, 11, 9), (6, 12, 12)]
    marks = [sp.Integer(0), -sp.Rational(3, 4),
             -sp.Rational(2, 5) + sp.I * sp.Rational(3, 7), sp.I,
             sp.Rational(1, 5) - sp.I * sp.Rational(1, 3)]
    for k, m, n in boards:
        for u in marks:
            age = age_gap_transform(k, m, n, u)
            recurrence = catalog_transform(k, m, n, sp.Rational(m * n, k) * u)
            assert sp.cancel(age - recurrence) == 0, (k, m, n, u)
    print(f"Matched {len(boards) * len(marks)} Gaussian-rational evaluations on {len(boards)} boards.")


if __name__ == "__main__":
    main()
