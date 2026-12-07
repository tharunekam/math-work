"""Certify the least degree of all scalar projections of specimen 323's finite signed data.

Run with Python 3. Uses integer arithmetic modulo 3 and the original Bose-planar
catalogue row only. A sextic certificate interpolates these 109 directions; its
other values have no asserted Steiner properties.
"""
from itertools import combinations_with_replacement, product
import json

ROWS = ("010000", "000010", "211222", "001000", "100000", "011111", "000000", "000100", "000001")
PHASE = (2, 2, 0, 2, 0, 1, 0, 0, 1)
TRIPLES = "018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470".split()
SOURCE = "b64214ec2bc8459016e98b38bdd3a4be5cb333ce"
N = 3**7


def digits(n):
    return tuple(n // 3**i % 3 for i in range(7))


def encode(v):
    return sum(x*3**i for i, x in enumerate(v))


def combine(a, b, c=1):
    return tuple((x+c*y) % 3 for x, y in zip(a,b))


def projective(v):
    return min(encode(v), encode(tuple(-x % 3 for x in v)))


def native():
    def point(i, offset):
        return digits(3*int(ROWS[i], 3)+(PHASE[i]+offset) % 3)
    signs = {1: (0,)*7}
    for triple in TRIPLES:
        i,j,k = map(int,triple)
        x,y,z = point(i,0),point(j,0),point(k,1)
        total = combine(x,combine(y,z))
        for a,b in [(x,y),(x,z),(y,z)]:
            d = projective(combine(a,b,-1))
            assert d not in signs
            signs[d] = total
    assert len(signs) == 109
    return signs


def solve_columns(rows, output):
    """Gauss-Jordan elimination on [rows | output], with the free variables zero."""
    A = [list(x)+list(y) for x,y in zip(rows,output)]
    n = len(rows[0])
    m = len(output[0])
    pivot = []
    for j in range(n):
        r = len(pivot)
        q = next((q for q in range(r,len(A)) if A[q][j]), None)
        if q is None:
            continue
        A[r],A[q] = A[q],A[r]
        multiplier = A[r][j]
        A[r] = [v*multiplier % 3 for v in A[r]]
        for q,B in enumerate(A):
            if q != r and B[j]:
                t = B[j]
                A[q] = [(b-t*a) % 3 for a,b in zip(A[r],B)]
        pivot.append(j)
    residuals = [a[n:] for a in A[len(pivot):] if any(a[n:])]
    coeff = [[0]*m for _ in range(n)]
    for j,a in zip(pivot,A):
        coeff[j] = a[n:]
    return pivot, coeff, residuals


def evaluations(data, exponents):
    def one(x,e):
        term = 1
        for v,p in zip(x,e):
            term = term*v**p % 3
        return term
    return [[one(x,e) for e in exponents] for x in data]


def multiply(X,Y):
    return [[sum(a*b for a,b in zip(x,y)) % 3 for y in zip(*Y)] for x in X]


def certify():
    D = native()
    fibres = []
    for h in range(1,3**6):
        xs = [digits(3*h+t) for t in range(3)]
        if projective(xs[0]) != 3*h:
            continue
        ds = [projective(x) for x in xs]
        if all(d in D for d in ds):
            fibres.append((h,tuple(sum(v) % 3 for v in zip(*(D[d] for d in ds)))))
    assert len(fibres) == 36
    A = []
    for h,_ in fibres:
        x = digits(h)[:6]
        A.append([1]+[x[i]*x[j] % 3 for i,j in combinations_with_replacement(range(6),2)])
    Y = [v for _,v in fibres]
    X = [f+list(v) for f,v in zip(A,Y)]
    expected = [[0]*22+[int(i==j) for j in range(7)] for i in range(7)]
    _,dual,residual = solve_columns(list(zip(*X)),list(zip(*expected)))
    assert not residual and multiply(list(zip(*dual)),X) == expected
    # Each dual word kills all even quadratic functions of h; its signed sum
    # is a named unit vector. Retain just the nonzero summands for replay.
    relations = [[[3*h,a] for (h,_),a in zip(fibres,w) if a] for w in zip(*dual)]
    ranked = []
    terms = None
    for at_origin in (False,True):
        data = sorted(({0:(0,)*7}|D).items()) if at_origin else sorted(D.items())
        X0 = [digits(x) for x,_ in data]
        Y0 = [v for _,v in data]
        all_e = list(product(range(3),repeat=7))
        for k in (0,2,4,6):
            E = [e for e in all_e if sum(e)<=k and sum(e)%2==0]
            M = evaluations(X0,E)
            piv,C,R = solve_columns(M,Y0)
            extra = len(solve_columns(R, [[0] for _ in R])[0]) if R else 0
            ranked.append([at_origin,k,len(E),len(piv),len(piv)+extra])
            if k == 6:
                assert not R and multiply(M,C) == list(map(list,Y0))
                if at_origin:
                    terms = [[encode(e),encode(c)] for e,c in zip(E,C) if any(c)]
    assert ranked == [[False,0,1,1,8],[False,2,29,29,36],[False,4,190,94,101],
                      [False,6,547,109,109],[True,0,1,1,8],[True,2,29,29,36],
                      [True,4,190,94,101],[True,6,547,110,110]]
    assert terms is not None
    return dict(source=SOURCE,specimen=323,original_projective_labels=109,
                horizontal_fibres=[[3*h,encode(y)] for h,y in fibres],
                dual_fibre_weights=relations,even_quadratic_trace_columns=22,
                verified_trace_identities=7*29,interpolation_ranks=ranked,
                sextic_coefficients=terms,coefficient_encoding="Exponents and vector coefficients use seven least-significant-first ternary digits.",
                conclusion="Every nonzero scalar projection of the original data has minimum interpolation degree 6. The sextic interpolant is a partial-data witness only.")


if __name__ == "__main__":
    print(json.dumps(certify(),sort_keys=True,separators=(",",":")))
