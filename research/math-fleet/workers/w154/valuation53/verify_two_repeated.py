"""Verify the two disjoint successor paths and all numerical inputs at level 23."""
from math import isqrt, prod

Q = 970157363036161
LUCAS = {
    50266033: (5, {2: 4, 3: 1, 107: 1, 9787: 1}),
    201064133: (2, {2: 2, 50266033: 1}),
    Q: (14, {2: 24, 3: 1, 5: 1, 13: 2, 22811: 1}),
}


def prime(n):
    if n not in LUCAS:
        return 2 <= n < 30000 and all(n % d for d in range(2, isqrt(n) + 1))
    g, factors = LUCAS[n]
    return (all(prime(p) for p in factors)
            and prod(p**a for p, a in factors.items()) == n - 1
            and pow(g, n - 1, n) == 1
            and all(pow(g, (n - 1) // p, n) != 1 for p in factors))


def check():
    assert prime(Q) and pow(53, 2**23, Q) == Q - 1
    assert Q + 1 == 2 * 7 * 47 * 7333 * 201064133
    paths = [(7333, 193, 97, 7), (201064133, 17, 3)]
    assert set(paths[0]).isdisjoint(paths[1])
    for path in paths:
        assert all(p not in (2, 53, Q) and prime(p) for p in path)
        assert (Q + 1) % path[0] == 0
        assert all((p + 1) % r == 0 for p, r in zip(path[:-2], path[1:-1]))
        assert (path[-2] + 1) % path[-1]**2 == 0
    print("Verified both disjoint paths, all primalities and the level-23 seed.")


if __name__ == "__main__":
    check()
