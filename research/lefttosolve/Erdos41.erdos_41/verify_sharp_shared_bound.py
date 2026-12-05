"""Check sharp near-extremizers for the nonzero shared-vertex shift bound."""
from itertools import combinations, product
from verify_three_sum_pattern_copies import b3


def verify(length):
    base = 6 * length + 7
    q = [[], [], []]
    groups = list(combinations(range(3), 2))
    scale = base ** (4 + 3 * length)
    for idx, (i, j) in enumerate(groups):
        b = base ** (1 + idx)
        for s in range(length):
            private = base ** (4 + idx * length + s)
            q[i].append(scale + private)
            q[j].append(scale + b + s - private)
    a = sum(q, [])
    assert min(a) > 0 and b3(a)
    assert not any(x + 1 in set(a) for x in a)
    triples = {sum(row): set(row) for row in product(*q)}
    bad = sum(s + 1 in triples and not v.isdisjoint(triples[s + 1]) for s, v in triples.items())
    m = 2 * length
    assert 6 * length * (length - 1) <= bad <= m * ((3 * m - 1) // 2)
    print(f"m={m}: B(1)={bad}, lower construction={6 * length * (length - 1)}, "
          f"universal upper={m * ((3 * m - 1) // 2)}")


if __name__ == "__main__":
    for n in [2, 3, 4, 6, 8, 10]:
        verify(n)
