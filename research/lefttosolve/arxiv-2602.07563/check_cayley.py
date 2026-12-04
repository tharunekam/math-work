"""Check the normalized recurrence by independent backward path enumeration."""
from fractions import Fraction as F
from functools import cache


def backward(k, m, n, u):
    @cache
    def visit(i, alive):
        if i > k:
            return F(1)
        cost_rate = F(m * n * alive, k * (n - k + i))
        total_rate = m - i + alive
        rhs = (m - i) * visit(i + 1, alive + 1)
        if alive:
            rhs += alive * visit(i, alive - 1)
        return rhs / (total_rate - cost_rate * u)

    return visit(1, 1)


def normalized(k, m, n, u):
    row = [F(1)]
    reference = F(1)
    for i in range(1, k + 1):
        a = F(n * i, k * (n - k + i))
        w = 1 / (1 - a * u)
        reference *= F(m - i, m) * w
        previous = row
        row = [F(1)]
        for d in range(1, i + 1):
            x = 1 - F(d, i) + d * (F(1, i) - F(1, m)) * w
            inject = previous[d] if d < len(previous) else F(0)
            row.append((inject + F(i - d + 1, m) * w * row[d - 1]) / x)
    return reference * sum(row)


def cmul(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def run():
    count = 0
    for k in range(1, 9):
        for m in range(k + 1, k + 5):
            for n in range(k, k + 5):
                for u in [F(-2, 3), F(-1, 7), F(0), F(3, 7), F(14, 15)]:
                    assert normalized(k, m, n, u) == backward(k, m, n, u)
                    count += 1
    rays = [(F(1), F(0))]
    for i in [1, 2, 3]:
        rays.append(cmul(rays[-1], (1, 8 * F(5 - i, i * (5 - 1)))))
    assert rays[2] == (-23, 11)
    assert rays[3] == (F(-113, 3), F(-59, 3))
    for coord in [0, 1]:
        assert 2600 * rays[0][coord] + 59 * rays[2][coord] + 33 * rays[3][coord] == 0
    print(f"{count} exact transform agreements. Three-ray dependence verified.")


if __name__ == "__main__":
    run()
