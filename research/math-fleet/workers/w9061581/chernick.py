"""Reproduce the finite arithmetic in the Chernick-family exclusion."""

from math import isqrt


def cycle_length(n):
    t = 1
    count = 0
    while True:
        t += n
        t //= t & -t
        count += 1
        if t == 1:
            return count


def verify():
    cases = []
    curves = set()
    for m, scale, base in ((1, 9, 9), (3, 1, 3)):
        assert scale**2 * 9 * m == base**3
        for j in range(3):
            parameter = -23 * scale**2 * 4**j
            curves.add(parameter)
            assert parameter**2 < 2**30
        for t in range(86):
            value = 144 * m * 2**t - 23
            y = isqrt(value)
            if y**2 != value:
                continue
            q, j = divmod(t + 4, 3)
            x_curve = base * 2**(q + j)
            y_curve = scale * 2**j * y
            parameter = -23 * scale**2 * 4**j
            assert y_curve**2 == x_curve**3 + parameter
            cases.append((m, t, y))
    assert sorted(curves) == [-29808, -7452, -1863, -368, -92, -23]
    assert cases == [(1, 0, 11), (3, 1, 29), (3, 4, 83)]
    positive = [(y - 11) // 72 for _, _, y in cases if y > 11 and (y - 11) % 72 == 0]
    assert positive == [1]
    n = 7 * 13 * 19
    c = cycle_length(n)
    assert (n, c, divmod(n - 1, c)) == (1729, 18, (96, 0))
    assert 96 & 95
    print("Mordell parameters:", sorted(curves))
    print("Square discriminants (m, t, sqrt):", cases)
    print("Positive integral k:", positive)
    print("n = 1729, first return = 18, quotient = 96.")


if __name__ == "__main__":
    verify()
