"""Compare square normalization with independent finite-state backward expectations."""
from fractions import Fraction as F
from functools import cache
from math import factorial


def backward(k, u):
    @cache
    def remaining(stage, alive):
        if stage == k:
            return (1 - u) ** (-alive)
        rate = k - stage + alive
        value = (k - stage) * remaining(stage + 1, alive + 1)
        if alive:
            value += alive * remaining(stage, alive - 1)
        return value / (rate - F(k * alive, stage) * u)

    return remaining(1, 1)


def forward(k, u):
    w = 1 / (1 - u)
    p = [F(1)]
    for i in range(1, k):
        last, p = p, [F(1)]
        for d in range(1, i + 1):
            prior = last[d] if d < len(last) else F(0)
            x = 1 - F(d, i) + F(d * (k - i), i * k) * w
            p.append((prior + F(i - d + 1, k) * p[d - 1]) / x)
    return F(factorial(k - 1), k ** (k - 1)) * w ** (2 * k - 1) * sum(p)


def run():
    count = 0
    for k in range(1, 15):
        for u in [F(-7, 8), F(-1, 5), F(0), F(2, 3), F(99, 100)]:
            assert forward(k, u) == backward(k, u)
            count += 1
    print(f"{count} square terminal-transform identities verified exactly.")


if __name__ == "__main__":
    run()
