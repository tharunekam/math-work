"""Exact certificates for the trace obstruction and the PG(2,3) example."""
from itertools import combinations
import json
from math import isqrt


def determinant(matrix):
    """Fraction-free elimination with exact divisions and row interchanges."""
    m = [row.copy() for row in matrix]
    n = len(m)
    sign, previous = 1, 1
    for i in range(n - 1):
        if m[i][i] == 0:
            swap = next((j for j in range(i + 1, n) if m[j][i]), None)
            if swap is None:
                return 0
            m[i], m[swap] = m[swap], m[i]
            sign = -sign
        pivot = m[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                numerator = pivot * m[j][k] - m[j][i] * m[i][k]
                m[j][k], remainder = divmod(numerator, previous)
                assert remainder == 0
            m[j][i] = 0
        previous = pivot
    return sign * m[-1][-1]


def times_x(vec):
    """Multiply in Z[X]/(X^6+X^4+X+1) in ascending power order."""
    overflow = vec[-1]
    shifted = [0] + vec[:-1]
    for index in (0, 1, 4):
        shifted[index] -= overflow
    return shifted


def prime_circulant(p):
    assert p > 2 and all(p % d for d in range(2, isqrt(p) + 1))
    s = (0, 1, 4, 6)
    used = {(b-a) % p for a in s for b in s if a != b}
    assert used == {a % p for a in range(-6, 7) if a}
    r = p - 1 - len(used)
    assert r == p - 13 and 25 <= p < 49
    # The columns are the images of X^j under multiplication by Phi_p.
    phi = [0] * 6
    power = [1] + [0] * 5
    for _ in range(p):
        phi = [a+b for a, b in zip(phi, power)]
        power = times_x(power)
    columns = []
    column = phi
    for _ in range(6):
        columns.append(column)
        column = times_x(column)
    norm = determinant([list(row) for row in zip(*columns)])
    lower = isqrt(norm)
    assert lower**2 < norm < (lower+1)**2
    return dict(p=p, degree=r, phi_mod_f=phi, norm=norm, isqrt=lower)


def projective_plane():
    points = [(1, y, z) for y in range(3) for z in range(3)]
    points += [(0, 1, z) for z in range(3)] + [(0, 0, 1)]
    rows = [sum(1 << j for j, q in enumerate(points) if sum(a*b for a, b in zip(p, q)) % 3 == 0)
            for p in points]
    assert all(row.bit_count() == 4 for row in rows)
    assert all((a & b).bit_count() == 1 for a, b in combinations(rows, 2))
    assert all(((rows[i] >> j) & 1) == ((rows[j] >> i) & 1)
               for i in range(13) for j in range(13))
    adj = [row << 13 for row in rows] + rows
    valid = 0
    for i, j in combinations(range(26), 2):
        expect = int((i < 13) == (j < 13))
        assert (adj[i] & adj[j]).bit_count() == expect
        valid += 1
    x = [1]*13 + [-1]*13
    assert all(sum(x[j] for j in range(26) if adj[i] & (1 << j)) == -4*x[i]
               for i in range(26))
    return dict(order=26, degree=4, leave_degree=13, theta=-4,
                distinct_unordered_pairs=valid, incidence_masks=rows)


if __name__ == "__main__":
    print(json.dumps(dict(prime_circulants=[prime_circulant(p) for p in (29, 31, 37, 41, 43, 47)],
                          projective_plane=projective_plane()), indent=2))
