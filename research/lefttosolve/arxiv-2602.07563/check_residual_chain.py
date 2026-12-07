"""Check the residual parent process against the original saturated ghost queue."""
from fractions import Fraction as F
from functools import cache
from math import comb


def residual(i, m, u):
    @cache
    def r(s, q):
        if s == 0:
            assert q == 0
            return F(1)
        b = F(s - 1, m)
        grow = F(0)
        for h in range(q + 1):
            p = comb(q, h) * F(s - 1, s) ** h * F(1, s) ** (q - h)
            if p:
                value = (1 - b) * r(s - 1, h)
                if b:
                    value += b * r(s - 1, h + 1)
                grow += p * value
        loss = q * r(s, q - 1) if q else F(0)
        reward = F(m * q, m - s) if q else F(0)
        return (s * grow + loss) / (s + q - u * reward)

    return r(i, 0)


def ghost(i, m, u):
    @cache
    def f(j, a):
        if j > i:
            return F(1)
        if j == m:
            return (1 - u) ** (-a)
        arrive = (m - j) * f(j + 1, a + 1)
        die = a * f(j, a - 1) if a else F(0)
        return (arrive + die) / (m - j + a - u * m * a / j)
    return f(1, 1)


def newton(i, m, u):
    previous = [F(1)] + [F(0)] * i
    for s in range(1, i + 1):
        b = F(s - 1, m)
        row = []
        for h in range(i - s + 1):
            prior = F(s) * F(s - 1, s) ** h * (previous[h] + b * (h + 1) * previous[h + 1])
            c = F(m, m - s) if h else F(0)
            numerator = prior + (u * c * row[h - 1] if h else F(0))
            row.append(numerator / (s + h - u * c * h))
        previous = row
    return previous[0]


def main():
    count = 0
    for i in range(1, 13):
        for m in sorted({i, i + 1, 2 * i, 3 * i + 4}):
            for u in [F(-9, 8), F(-2, 3), F(0), F(1, 3), F(5, 6)]:
                c = residual(i, m, u)
                assert c == ghost(i, m, u) * (1-u)**i, (i, m, u)
                assert c == newton(i, m, u), (i, m, u)
                count += 1
    print(count, "exact three-way agreements across square and nonsquare saturated arrays")


if __name__ == "__main__":
    main()
