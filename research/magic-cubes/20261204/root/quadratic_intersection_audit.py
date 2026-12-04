"""Independent scalar-arithmetic audit of the twelve quadratic trace fibres.

No imports from the construction or its vectorized finite-field implementation.
Run from any directory; the JSON report is written beside this file.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json

P = 43
Q = P * P
ETA = 2
assert pow(ETA, (P - 1) // 2, P) == P - 1


def add(x, y):
    return (x % P + y % P) % P + P * ((x // P + y // P) % P)


def neg(x):
    return (-x % P) + P * ((- (x // P)) % P)


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    a, b, c, d = x % P, x // P, y % P, y // P
    return (a * c + ETA * b * d) % P + P * ((a * d + b * c) % P)


def inv(x):
    assert x
    a, b = x % P, x // P
    z = pow((a * a - ETA * b * b) % P, -1, P)
    return a * z % P + P * (-b * z % P)


def scale(x, n):
    return (x % P) * n % P + P * (((x // P) * n) % P)


def power(x, n):
    if n < 0:
        return power(inv(x), -n)
    y = 1
    while n:
        if n & 1:
            y = mul(y, x)
        x = mul(x, x)
        n //= 2
    return y


def eadd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    z, w = b
    if x == z:
        if add(y, w) == 0:
            return None
        assert y == w
        m = mul(scale(mul(x, x), 3), inv(scale(y, 2)))
    else:
        m = mul(sub(y, w), inv(sub(x, z)))
    v = sub(sub(mul(m, m), x), z)
    return v, sub(mul(m, sub(x, v)), y)


def eneg(a):
    return None if a is None else (a[0], neg(a[1]))


def emul(n, a):
    if n < 0:
        return emul(-n, eneg(a))
    r = None
    for _ in range(n):
        r = eadd(r, a)
    return r


def seed(u):
    a, b = Fraction(1), Fraction(u)
    out = [(a, b)]
    for i in range(4):
        a3, b3 = a**3, b**3
        a, b = b * (2*a3-b3)/(a3+b3), a*(2*b3-a3)/(a3+b3)
        if i % 2:
            out.append((a, b))
    assert all(b**3-a**3 == u**3-1 for a, b in out)
    return [[v.numerator * pow(v.denominator, -1, P) % P for v in row] for row in out]


def image(column, axis, gap):
    h, j, k, w = column
    a = (h, j)[axis]
    den = sub(k, a)
    if den == 0:
        assert w == 0
        return None
    x = scale(mul(w, inv(den)), 12 * gap)
    y = scale(mul(add(k, a), inv(den)), 36 * gap)
    assert mul(y, y) == add(power(x, 3), (-432*gap*gap) % P)
    return x, y


ROOTS = {}
for x in range(Q):
    ROOTS.setdefault(power(x, 3), []).append(x)
MU = ROOTS[1]
assert len(MU) == 3 and all(x < P for x in MU)


def check(u, traces):
    rows = seed(u)
    a = (rows[1][0]**3 - rows[0][0]**3) % P
    b = (rows[2][0]**3 - rows[0][0]**3) % P
    assert a and b and (b-a) % P
    columns = []
    for h in range(Q):
        hc = power(h, 3)
        for j, k in product(ROOTS.get(add(hc, a), []), ROOTS.get(add(hc, b), [])):
            columns.append((h, j, k, 1))
    columns += [(1, j, k, 0) for j, k in product(MU, repeat=2)]
    def images(c):
        return image(c, 0, b), image(c, 1, (b-a) % P)
    indexed = {images(c): c for c in columns}
    assert len(indexed) == len(columns)
    old = set((1, j, k, 0) for j, k in product(MU, repeat=2))
    for r in (0, 1):
        old.update((*[mul(rows[i][r], z[i]) for i in range(3)], 1)
                   for z in product(MU, repeat=3))
    assert len(old) == 63 and all(images(c) in indexed for c in old)
    basis = [images(tuple(rows[i][r] for i in range(3)) + (1,)) for r in (0, 1)]
    results = []
    for tr in traces:
        t = tuple(eadd(emul(tr[2*i], basis[0][i]), emul(tr[2*i+1], basis[1][i])) for i in (0, 1))
        pairs = []
        for pt, c in indexed.items():
            d = indexed.get(tuple(eadd(x, eneg(y)) for x, y in zip(t, pt)))
            if d is not None:
                pairs.append((c, d))
        assert all(c in old and d in old for c, d in pairs)
        tangencies = []
        if any(tr):
            for c, d in pairs:
                h, j, k, w = c
                h1, j1, k1, w1 = d
                if mul(power(h, 2), power(j1, 2)) != mul(power(h1, 2), power(j, 2)):
                    continue
                assert w and w1 and h and j and k and h1 and j1 and k1
                cv = mul(mul(power(k, 2), h), power(j, -5))
                dv = mul(mul(power(k1, 2), h1), power(j1, -5))
                assert add(cv, dv) != 0
                tangencies.append((c, d))
        else:
            assert all(c[3] == d[3] == 0 for c, d in pairs)
        results.append({'trace':tr,'p':P,'u':u,'column_points_Fp2':len(columns),
                        'intersection_points_Fp2':len(pairs),'all_old':True,
                        'finite_double_contacts':len(tangencies),
                        'nonzero_curvature_sums':True if any(tr) else None,
                        'residual_degree':18-len(pairs)-len(tangencies) if any(tr) else None,
                        'zero_trace_finite_points':None if any(tr) else 0})
    return results


def main():
    at4 = [(-1,0,-1,0),(-1,0,2,0),(0,-1,0,-1),(0,0,0,0),
           (0,1,0,1),(0,2,0,2),(1,0,1,0),(1,1,1,1),
           (2,0,-1,0),(2,0,2,0)]
    results = check(4, at4) + check(5, [(0,2,0,-1)]) + check(9, [(0,-1,0,2)])
    report = {'prime':P,'quadratic_nonsquare':ETA,'implementation':'independent scalar field arithmetic; exact Fraction seed',
              'cases':results,'passed':True,'scope':'arithmetic and finite contacts only; generic identities and specialization argument require separate proof review'}
    output = Path(__file__).with_suffix('.json')
    output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
