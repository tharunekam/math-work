"""Necessary incidence counts for selected subspace-design blocks used as lines."""


def q_integer(q, dimension):
    return (q**dimension - 1) // (q - 1)


def admissible(q, line_dimension, plane_dimension, ambient_dimension):
    a, b, n = line_dimension, plane_dimension, ambient_dimension
    if (b - 1) % (a - 1) or (n - 1) % (a - 1) or (n - a) % (b - a):
        return False
    k, m, v = (q_integer(q, t) for t in (a, b, n))
    if m <= k * k:
        return False
    if any(x * (x - 1) % (k * (k - 1)) for x in (m, v)):
        return False
    d, r = (v - 1) // (k - 1), (m - 1) // (k - 1)
    if d < r * (r - 1) + 1:
        return False
    return d * (d - 1) % (r * (r - 1)) == 0 and v * d * (d - 1) % (m * r * (r - 1)) == 0


if __name__ == "__main__":
    for q, a in [(2, 3), (2, 4), (3, 3), (2, 5)]:
        dimensions = [(n, b) for n in range(a + 2, 100) for b in range(a + 1, n)
                      if admissible(q, a, b, n)]
        print(f"q={q}, a={a}, n<100: {dimensions}")
    assert not any(admissible(2, 3, b, 13) for b in range(4, 13))
    assert admissible(2, 3, 7, 15)
