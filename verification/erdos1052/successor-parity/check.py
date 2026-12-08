"""Check five obstructions for the exponent of 53 by exact integer arithmetic."""

from functools import cache
from math import isqrt


# Each path starts at the seed. For a single path, r² divides the last
# successor. For a pair, r divides the successors of two distinct vertices.
CASES = (
    (18, 337, ((8349429006337, 10201813), (8349429006337,)), 7),
    (18, 9419, ((474073792513, 89),), 3),
    (18, 13337, ((881046061057, 3881, 647),), 3),
    (24, 2707, ((149327557165057, 19889),), 3),
    (24, 38959, ((70591344279553, 95136582587, 17),), 3),
)


@cache
def prime(value):
    if value < 2 or value % 2 == 0:
        return value == 2
    return all(value % d for d in range(3, isqrt(value) + 1, 2))


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def check_case(level, d, paths, r):
    q = paths[0][0]
    require(prime(d) and d % 2 == 1, (level, d))
    require(prime(r) and r not in (2, 53), r)
    require(pow(53, (1 << level) * d, q) == q - 1, q)
    require(q % 12 == 1 and (q + 1) % 53 == 0 and (q + 1) % (53**2) != 0, q)
    for path in paths:
        require(path[0] == q, path)
        for p in path:
            require(prime(p) and p not in (2, 53), p)
        for p, child in zip(path, path[1:]):
            require((p + 1) % child == 0, (p, child))
    if len(paths) == 1:
        require((paths[0][-1] + 1) % (r * r) == 0, paths)
    else:
        require(len(paths) == 2 and paths[0][-1] != paths[1][-1], paths)
        require(all((p[-1] + 1) % r == 0 for p in paths), (paths, r))
    print(f"k={level} d={d} q={q} r={r}: verified")


if __name__ == "__main__":
    for case in CASES:
        check_case(*case)
