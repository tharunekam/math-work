"""Enumerate every subspace containing 1 in two small extension fields."""
from itertools import product


def check_field(q, degree, constant):
    # Elements are coefficient vectors modulo X^degree + X + constant.
    elements = list(product(range(q), repeat=degree))
    size = len(elements)
    index = {v: i for i, v in enumerate(elements)}
    one = index[(1,) + (0,) * (degree - 1)]
    plus = [[index[tuple((x + y) % q for x, y in zip(a, b))] for b in elements] for a in elements]

    def multiply(a, b):
        c = [0] * (2 * degree - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        for d in range(len(c) - 1, degree - 1, -1):
            c[d - degree] -= constant * c[d]
            c[d - degree + 1] -= c[d]
        return index[tuple(x % q for x in c[:degree])]

    times = [[multiply(a, b) for b in elements] for a in elements]
    assert all(one in row for row in times[1:]), 'The chosen quotient must be a field'
    powers = {q ** d: d for d in range(degree + 1)}

    def extend(space, v):
        result = set(space)
        shift = 0
        for _ in range(1, q):
            shift = plus[shift][v]
            result.update(plus[shift][u] for u in space)
        return frozenset(result)

    first = extend({0}, one)
    seen = {first}
    pending = [first]
    small, equality = 0, 0
    while pending:
        current = pending.pop()
        square_span = frozenset({0})
        for a in current:
            for b in current:
                v = times[a][b]
                if v not in square_span:
                    square_span = extend(square_span, v)
        n, m = powers[len(current)], powers[len(square_span)]
        closed = all(times[a][b] in square_span for a in square_span for b in square_span)
        if 2 * m < 3 * n:
            assert closed
            small += 1
        if 2 * m == 3 * n and not closed:
            equality += 1
        for v in range(size):
            if v not in current:
                enlarged = extend(current, v)
                if enlarged not in seen:
                    seen.add(enlarged)
                    pending.append(enlarged)
    return len(seen), small, equality


if __name__ == '__main__':
    for q, degree, constant in [(3, 4, 2), (2, 6, 1)]:
        total, small, boundary = check_field(q, degree, constant)
        print(f'F_({q}^{degree}): {total} subspaces containing 1; {small} below threshold; '
              f'{boundary} nonfield product spaces at equality.')
