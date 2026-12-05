"""Replay one comparable-coordinate example against all unit rows through height 30."""
from math import gcd

from verify import pair_rows, square_root_rows


def check():
    r, u, v = 10007, 10049, 10103
    assert all(r % k for k in range(2, 101))
    assert gcd(u, v) == 1 and (u % 8, v % 8) == (1, 7)
    c, remainder = divmod(r*r - 1 - u*u - v*v - 2*u - 4*v, 8)
    assert remainder == 0
    a = c * pow(u, -1, v) % v
    b, remainder = divmod(c - u*a, v)
    assert remainder == 0
    z, w = 1 + 4*a, 2 + 4*b
    x, y = (1, r, z, w), (1, 1, z+u, w+v)
    n = sum(t*t for t in x)
    assert n == sum(t*t for t in y) and n % 8 == 7
    checked = integral = 0
    for d in range(1, 31):
        rows = set(pair_rows(d))
        assert rows == set(square_root_rows(d))
        for row in rows:
            if gcd(d, *row) != 1 or row[1:] == (0,0,0):
                continue
            checked += 1
            t, remainder = divmod(abs(sum(i*j for i, j in zip(row, x))), d)
            if remainder or t == 0:
                continue
            integral += 1
            while gcd(t, 30) > 1:
                t //= gcd(t, 30)
            assert t != 1
    print('n', n, 'input', x, 'witness', y)
    print('primitive nonaxis rows tested', checked, 'nonzero integral outputs', integral)


if __name__ == '__main__':
    check()
