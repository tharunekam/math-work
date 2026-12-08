from math import isqrt, prod

rows = [
    (1,0,0,3,7,[2,2,2,3]),
    (1,1,0,3,31,[3,7]),
    (2,0,0,3,31,[3,7]),
    (3,0,4,9,19,[2,2,2,2,24413]),
    (1,0,4,9,5167,[2,2,2,3,3,5,5,7,31]),
    (2,0,4,27,163,[3,130201]),
    (6,0,4,27,271,[5,7,11161]),
    (1,1,4,27,487,[3,5,5,83,251]),
    (2,0,13,27,4159,[3,67,109,439,381061,406573]),
    (6,0,13,27,31051,[5,7,132329,321734058809]),
    (1,1,13,27,16018507,[3,5,5,113,353,12241,162760417]),
]


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


for r, c, h, order, q, factors in rows:
    assert prime(q) and q % 4 == 3
    assert pow(25, order, q) == 1
    assert pow(25, order // 3, q) != 1
    assert pow(25, order, q*q) != 1
    assert abs(r*r + 4**c * 25**h - 26) == prod(factors)
    assert all(prime(p) and (p % 4 != 3 or p < q) for p in factors)

for d in range(27):
    if d % 3 == 0:
        assert all((70 - k*pow(25, d, 9)) % 9 in (3,6) for k in (1,4))
        assert {(r,c) for r,c,h,m,q,fs in rows if d%m == h} == {(1,0),(1,1),(2,0)}
    elif d in (4, 13):
        assert (70 - pow(25, d, 81)) % 81 in (27, 54)
        assert (70 - 4*pow(25, d, 9)) % 9 in (3, 6)
        assert {(r,c) for r,c,h,m,q,fs in rows if d % m == h} == {
            (1,0), (2,0), (3,0), (6,0), (1,1)
        }

print("All ten prime chains, factorizations, orders and odd valuations verified.")
