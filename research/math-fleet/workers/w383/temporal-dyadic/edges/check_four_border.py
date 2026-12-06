"""Direct Laurent-cone replay of 4-step boundary aggregation at quarter-lattice sites."""
from itertools import product

weights = ((-3, -2, 0, 2, 3), (-2, 0, 2), (-1, 0, 1), (0,))


def left(s, i):
    return s >= 2 and i == -s


def right(s, i):
    return (s % 2 == 1 and i in (s - 1, s - 2)) or (s % 4 == 3 and i == s - 3)


def response(f, m, b, j):
    return sum(f(4*m+b+u, 4*j+d) for u, ds in enumerate(weights) for d in ds) % 2


def check(last):
    checks = 0
    for m, b in product(range(last+1), range(4)):
        for j in range(-m-4, m+5):
            assert response(left, m, b, j) == ((j == -m) ^ (m == 0 and ((b == 0 and j == 0) or (b == 1 and j == -1))))
            assert response(right, m, b, j) == (b == 1 and j in (m-1, m))
            checks += 2
    return checks


if __name__ == '__main__':
    print(check(64), 'boundary-component checks')
