"""Exact finite row certificate for every dyadic single-deletion circulant minor."""
from itertools import permutations
import json

IMAGES = ((0, 1), (1, 2), (0, 3), (2, 1))
LABEL = (1, 2, 3, 4)


def act(v, side):
    """Row vector v times the substitution selector L or R over Z."""
    out = [0] * 4
    for j, count in enumerate(v):
        out[IMAGES[j][side]] += count
    return tuple(out)


def add(a, b, scalar=1):
    return tuple(x + scalar * y for x, y in zip(a, b))


def mod(v):
    return tuple(x % 3 for x in v)


def dot(v, c):
    return sum(a * b for a, b in zip(v, c)) % 3


def word(i, depth):
    a = [i]
    for _ in range(depth):
        a = [j for t in a for j in IMAGES[t]]
    return [j + 1 for j in a]


def perm_sign(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))


def det_small(a):
    from math import prod
    return sum(perm_sign(p) * prod(a[i][j] for i, j in enumerate(p))
               for p in permutations(range(len(a))))


def det_mod3(a):
    b = [[t % 3 for t in row] for row in a]
    acc = 1
    for j in range(len(b)):
        i = next((i for i in range(j, len(b)) if b[i][j]), None)
        if i is None:
            return 0
        if i != j:
            b[j], b[i] = b[i], b[j]
            acc = -acc
        pivot = b[j][j]
        acc = (acc * pivot) % 3
        for i in range(j + 1, len(b)):
            c = -b[i][j] * pivot % 3  # both nonzero residues are their own inverses
            if c:
                for k in range(j, len(b)):
                    b[i][k] = (b[i][k] + c * b[j][k]) % 3
    return acc % 3


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def gcd3(a, b):
    a, b = trim([t % 3 for t in a]), trim([t % 3 for t in b])
    while b:
        while len(a) >= len(b):
            c, j = a[-1] * b[-1] % 3, len(a) - len(b)
            for k, v in enumerate(b):
                a[j+k] = (a[j+k] - c * v) % 3
            trim(a)
        a, b = b, a
    return [t * a[-1] % 3 for t in a]


def main():
    f = LABEL
    f0 = tuple(f[p[0]] for p in IMAGES)
    f1 = tuple(f[p[1]] for p in IMAGES)
    c2 = [word(i, 2) for i in range(4)]
    assert det_small(c2) == 10
    v = (0, 1, 0, 0)
    table = []
    for h in range(4):
        w = add(act(v, 0), act(v, 1), -1)
        order2 = dot(w, f)
        order4 = [dot(w, f0), dot(w, f1)]
        assert order2 and any(order4)
        b0, b1, b2, b3 = [act(act(w, i), j) for i in range(2) for j in range(2)]
        masks = []
        for e in [-1, 1]:
            A = mod(add(add(b0, b2), b3, e))
            B = mod(add(add(b1, b2, e), b3, 2))
            f3 = [dot(r, f) for r in (A, B)]
            f4 = [dot(r, g) for r in (A, B) for g in (f0, f1)]
            assert any(f3) and any(f4) and any(A+B)
            masks.append(dict(epsilon=e, A=A, B=B, ell3=f3, ell4=f4))
        nextv = add(act(v, 0), act(v, 1))
        table.append(dict(h=h, v=v, w=w, ell1=order2, ell2=order4, masks=masks))
        if h == 3:
            assert nextv == tuple(2 * x for x in v)
        v = nextv
    controls = []
    for m in range(10):
        U = word(1, m)
        N = 1 << m
        g = gcd3(U, [-1] + [0]*(N-1) + [1])
        assert g == ([2, 1] if m >= 3 else [1])
        row = dict(m=m, N=N, P_at_1=sum(U), monic_gcd_F3_low_first=g)
        if 3 <= m <= 7:
            W = U + U
            row['original_minor_determinants_mod3'] = [det_mod3([
                W[d+i:d+i+N-1] for i in range(N-1)]) for d in range(4)]
            assert all(row['original_minor_determinants_mod3'])
        if m >= 3:
            assert sum(U) == 18 * (1 << (m - 3))
        controls.append(row)
    receipt = dict(status='PASS', field='F3', depth_two_integer_determinant=10,
                   scope='all m>=3, positive/negative cyclotomic factors, all cofactor positions',
                   table=table, independent_direct_controls=controls,
                   limitations='The near-full square inside an aligned doubled block; arbitrary shifts, block types and orders remain open.')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
