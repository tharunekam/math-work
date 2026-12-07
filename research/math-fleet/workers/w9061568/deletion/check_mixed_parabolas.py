"""Check the logarithmic mixed-line construction using integer discriminants."""

from itertools import combinations
from math import isqrt


def verify(m: int) -> tuple[int, int, int]:
    d = 3 ** (2 * m + 1)
    points = range(-2 * d, 2 * d + 1)
    four_lines = set()
    for x, y in combinations(points, 2):
        slope = x + y
        intercept = -x * y
        discriminant = slope**2 + 4 * (intercept - 4 * d)
        if discriminant <= 0:
            continue
        root = isqrt(discriminant)
        if root * root != discriminant or (slope - root) % 2:
            continue
        if (slope - root) // 2 in points and (slope + root) // 2 in points:
            four_lines.add((slope, intercept))

    constructed = set()
    for i in range(m + 1):
        u, v = 3 ** (2 * m + 1 - i), 3**i
        a, b = u + v, u - v
        assert a > b > 0 and a * a - b * b == 4 * d
        for t in range(d):
            line = (2 * t, a * a - t * t)
            assert all(x in points for x in (t - a, t + a, t - b, t + b))
            constructed.add(line)
    assert len(constructed) == d * (m + 1)
    assert constructed <= four_lines
    return 8 * d + 2, len(constructed), len(four_lines)


if __name__ == "__main__":
    for parameter in range(3):
        print(parameter, *verify(parameter))
