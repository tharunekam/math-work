"""Check the leading-monomial and finite count bounds in PolynomialPrefixes.md."""
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Keep Python assertions enabled.")


def polynomial(rng, degree, width, p):
    return tuple([rng.randrange(p) for _ in range(degree)] + [1] + [0]*(width-degree-1))


def multiply(a, b, p):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = (out[i+j] + x*y) % p
    return tuple(out)


def combination(coeffs, rows, p):
    return tuple(sum(c*x for c, x in zip(coeffs, col)) % p for col in zip(*rows))


def reduced(x, rows, p):
    x = list(x)
    for degree, row in reversed(rows):
        coefficient = x[degree]
        if coefficient:
            for i in range(degree+1):
                x[i] = (x[i] - coefficient*row[i]) % p
    return tuple(x)


def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def experiment(p, degrees, vertical_pivots, rng):
    n, width = len(degrees), max(degrees)+1
    v = [polynomial(rng, d, width, p) for d in degrees]
    w = [(d, polynomial(rng, d, 2*width-1, p)) for d in sorted(vertical_pivots)]
    products = {(i, j): reduced(multiply(v[i], v[j], p), w, p)
                for i in range(n) for j in range(i,n)}
    rules = [(2*degrees[i], i, i) for i in range(n)]
    rules += [(degrees[i]+degrees[i+1], i, i+1) for i in range(n-1)]
    checked = 0
    for h, i, j in rules:
        if h in vertical_pivots:
            continue
        support = [ij for ij, poly in products.items() if poly[h]]
        def weight(ij):
            f, g = (degrees[a] for a in ij)
            return f+g, f*f+g*g
        assert min(support, key=weight) == (i,j)
        assert sum(weight(ij) == weight((i,j)) for ij in support) == 1
        checked += 1

    # The graph section sends each basis vector to its square. This forces
    # at least n+1 solutions and allows collision tests with a varying kernel.
    squares = [multiply(x, x, p) for x in v]
    accepted = 0
    for coeffs in product(range(p), repeat=n):
        x = combination(coeffs, v, p)
        y = multiply(x, x, p)
        linear = combination(coeffs, squares, p)
        delta = tuple((a-b) % p for a, b in zip(y,linear))
        if not any(reduced(delta, w, p)):
            accepted += 1

    a = sum(2*d in vertical_pivots for d in degrees)
    e = sum(d+f in vertical_pivots for d, f in zip(degrees,degrees[1:]))
    assert accepted * 2**a * 3**e <= fibonacci(n+2)*p**a*4**e
    k = next(k for k in range(n+1) if accepted >= p**(n-k))
    if n > 2*k+1:
        assert len(w) >= 2*n-6*k-1
    return checked, accepted


def rank(rows, p):
    pivots = {}
    for row in rows:
        x = [i % p for i in row]
        for i in range(len(x)-1, -1, -1):
            if x[i] == 0:
                continue
            if i not in pivots:
                inv = pow(x[i], -1, p)
                pivots[i] = [(a*inv) % p for a in x]
                break
            c = x[i]
            for j in range(i+1):
                x[j] = (x[j]-c*pivots[i][j]) % p
    return len(pivots)


def check_popular_directions():
    # A nonlinear one-third sample with full parameter span and irregular pivots.
    p, n, k = 3, 7, 1
    degrees = [0, 2, 3, 7, 11, 12, 17]
    rng = Random(1191)
    basis = [polynomial(rng, d, 18, p) for d in degrees]
    coeffs = set(product(range(p), repeat=n))
    sample = {a for a in coeffs if a[0] == a[-1]**2 % p}
    assert len(sample) == p**(n-k) and rank(sample,p) == n
    functions = {a: combination(a,basis,p) for a in sample}
    squares = {a: multiply(x,x,p) for a,x in functions.items()}
    horizontal_and_vertical = [functions[a]+squares[a] for a in sample]
    assert rank(horizontal_and_vertical,p) - n >= 2*n-6*k-1

    def shifted(a, d):
        return tuple((x+y) % p for x,y in zip(a,d))

    def find_fiber(candidates):
        for d in sorted(candidates):
            fiber = [(a, shifted(a,d)) for a in sample if shifted(a,d) in sample]
            if len(fiber)*p >= (p-1)*p**(n-2*k):
                vals = [tuple((x-y) % p for x,y in zip(squares[b],squares[a]))
                        for a,b in fiber]
                rank_d = rank([tuple(x-y for x,y in zip(v,vals[0])) for v in vals],p)
                assert rank_d >= n-2*k
                return d, rank_d
        raise AssertionError("missing popular direction")

    d, rd = find_fiber(d for d in coeffs if any(d) and not any(d[k+1:]))
    e, re = find_fiber(e for e in coeffs if any(e[n-k-1:]))
    # Compare the full multiplication spaces dV and eV by exact linear algebra.
    dval, eval_ = combination(d,basis,p), combination(e,basis,p)
    rows = [multiply(z,v,p) for z in (dval,eval_) for v in basis]
    overlap = 2*n-rank(rows,p)
    assert overlap <= 2*k+1
    return len(sample), rd, re, overlap


def main():
    rng = Random(119102)
    trials = rules = maximum = 0
    for p in (3, 5, 7):
        for degrees in ([0,1,2], [0,2,5,6], [1,2,4,8]):
            for cutoff in (0, 1, 2, 3, 4):
                pivots = {j for j in range(2*max(degrees)+1) if rng.randrange(4)<cutoff}
                checked, accepted = experiment(p, degrees, pivots, rng)
                trials += 1
                rules += checked
                maximum = max(maximum, accepted)
    print(f"{trials} polynomial spaces, {rules} nonmissing leading rules, largest intersection {maximum}")
    marks, ld, hd, overlap = check_popular_directions()
    print(f"{marks}-point dense sample: vertical ranks {ld}, {hd}, overlap of multiplication spaces {overlap}")


if __name__ == "__main__":
    main()
