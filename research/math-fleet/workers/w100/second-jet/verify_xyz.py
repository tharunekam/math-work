"""Exact first- and second-jet arithmetic at the orthogonal ternary product."""
from itertools import combinations_with_replacement, permutations, product

N = 3
P = 1009
CUBICS = list(combinations_with_replacement(range(N), 3))
BASIS = [(l, *t) for l in range(N) for t in CUBICS]
SIGNS = [(1, j, k) for j, k in [(1, 1), (1, -1), (-1, 1), (-1, -1)]]
KERNEL = {
    (0, 0, 0, 0): (-1, 1), (0, 0, 1, 1): (-1, -3), (0, 0, 2, 2): (-3, 7),
    (1, 0, 0, 1): (1, -7), (1, 1, 1, 1): (1, -3), (1, 1, 2, 2): (3, -5),
    (2, 0, 0, 2): (-2, 8), (2, 1, 1, 2): (2, 0), (2, 2, 2, 2): (0, 2),
}
K, T = ([KERNEL.get(i, (0, 0))[n] for i in BASIS] for n in range(2))
C0 = {(0, 1, 2): 1}


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def rows(cubic, x):
    multiplication = [[0] * N for _ in range(N)]
    for triple, value in cubic.items():
        for i, j, k in set(permutations(triple)):
            multiplication[i][j] += value * x[k]
    field = [dot(row, x) for row in multiplication]
    output = [[] for _ in range(N)]
    for l, *triple in BASIS:
        jxx = [0] * N
        jxf = [0] * N
        for i, j, k in set(permutations(triple)):
            jxx[i] += x[j] * x[k]
            jxf[i] += x[j] * field[k]
        for i in range(N):
            output[i].append(2*x[l]*dot(multiplication[i], jxx)
                             + 5*field[l]*jxx[i] - 4*x[l]*jxf[i])
    return output


def modular_rank(matrix):
    pivots = {}
    for row in matrix:
        v = [a % P for a in row]
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j in pivots:
                v = [(a - v[j]*b) % P for a, b in zip(v, pivots[j])]
            else:
                pivots[j] = [(a * pow(v[j], -1, P)) % P for a in v]
                break
    return len(pivots)


def cubic_slice(jet, w):
    return {t: a for (l, *ts), a in zip(BASIS, jet)
            for t in [tuple(ts)] if l == w and a}


def quadratic_column(h, i, w):
    def normal_component(jet):
        matrix = rows(cubic_slice(jet, w), h)
        return [h[i]*a - h[0]*b for a, b in zip(matrix[i], matrix[0])]
    a = normal_component(K)
    b = normal_component(T)
    return [dot(a, K), dot(a, T) + dot(b, K), dot(b, T)]


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] += u*v
    return out


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i * val * determinant([r[:i] + r[i+1:] for r in a[1:]])
               for i, val in enumerate(a[0]))


def main():
    raw = [r for x in product(range(-2, 3), repeat=3) for r in rows(C0, x)]
    assert modular_rank(raw) == 28
    assert all(dot(r, K) == dot(r, T) == 0 for r in raw)
    assert K[BASIS.index((2, 1, 1, 2))] and T[BASIS.index((2, 2, 2, 2))]
    assert not T[BASIS.index((2, 1, 1, 2))] and not K[BASIS.index((2, 2, 2, 2))]
    projected = []
    for h in SIGNS:
        first = rows(C0, h)
        for i in (1, 2):
            assert all(h[i]*a == h[0]*b for a, b in zip(first[i], first[0]))
            projected.append([quadratic_column(h, i, w) for w in range(3)])
    chosen = [(1, 0, 1, 0), (1, 0, 2, 0), (1, 0, 2, 1),
              (2, 0, 2, 0), (2, 0, 2, 1)]
    coefficients = []
    for i, j, a, b in chosen:
        first = multiply(projected[i][a], projected[j][b])
        second = multiply(projected[j][a], projected[i][b])
        coefficients.append([u-v for u, v in zip(first, second)])
    result = determinant(coefficients)
    assert result == -204051433560311070720
    print("first-jet rank 28 of 30; exact kernel dimension 2")
    print("five independent prolonged minors; coefficient determinant", result)


if __name__ == "__main__":
    main()
