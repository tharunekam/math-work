"""Exact certificate for the last interrupted CP41 word of Erdős 1082(i).

Usage: python3 verify_quadratic.py <the original retry-results41.json>
Inputs and geometry are conditional on W05's n=18 diameter-graph reduction.
The program uses exact integer polynomials throughout. It requires SymPy.
"""
import hashlib
import itertools
import json
import math
import sys
from collections import Counter, defaultdict, deque
from functools import lru_cache
from pathlib import Path

import sympy as sp

x, y = sp.symbols("x y", real=True)
UPPER_X = sp.Rational(1, 4)
SITE_COUNT = 13
PREDECESSOR_SHA256 = "7cabeea8e396c393c36896718d674cf530cff959b05e6df4763776b89d1f65c1"


def cyclic_pair(a, b):
    return (a, b - a) if b - a <= 6 else (b, SITE_COUNT + a - b)


def path_forms(row):
    """Rebuild W05's squared path lengths without its coordinate solver."""
    marked, mask, word = set(row["J"]), row["mask"], row["word"]
    edges = []
    for i in range(SITE_COUNT):
        if (i - 6) % SITE_COUNT not in marked:
            edges.append((i, (i + 6) % SITE_COUNT))
        if i in marked and not (mask >> i) & 1:
            edges.append((i, (i + 5) % SITE_COUNT))
    neighbors = [[] for _ in range(SITE_COUNT)]
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    for i, fan in enumerate(neighbors):
        fan.sort(key=lambda j: (j - i) % SITE_COUNT)

    components = set()
    forms = {}
    for start in range(SITE_COUNT):
        paths = {start: [start]}
        todo = deque([start])
        while todo:
            i = todo.popleft()
            for j in neighbors[i]:
                if j not in paths:
                    paths[j] = paths[i] + [j]
                    todo.append(j)
        components.add(frozenset(paths))
        for end, path in paths.items():
            if end <= start:
                continue
            # The edge headings turn by signed sums of the two angle labels.
            headings = [(0, 0)]
            for a, i, b in zip(path, path[1:], path[2:]):
                fan = neighbors[i]
                left, right = fan.index(a), fan.index(b)
                h = list(headings[-1])
                for pos in range(min(left, right), max(left, right)):
                    label = int(word[fan[pos]])
                    assert label in (1, 2)
                    h[label - 1] += 1 if right > left else -1
                headings.append(tuple(h))
            # Square the absolute value of the alternating complex edge sum.
            coeff = Counter()
            for i, (a, b) in enumerate(headings):
                for j, (c, d) in enumerate(headings):
                    v = (a - c, b - d)
                    coeff[min(v, (-v[0], -v[1]))] += (-1) ** (i + j)
            forms[cyclic_pair(start, end)] = tuple(sorted(
                (angle, value) for angle, value in coeff.items() if value
            ))
    assert sorted(map(len, components)) == [2, 5, 6]
    assert len(edges) == SITE_COUNT - len(components) and len(forms) == 26
    return forms


def as_poly(expr):
    return sp.Poly(expr, x, domain=sp.ZZ)


def numerator(form, powers):
    """Use exp(i theta) = (1+i*t)^2/(1+t^2). Clear one common denominator."""
    total = 0
    for (a, b), weight in form:
        z = ((1 + sp.I * x) if a >= 0 else (1 - sp.I * x)) ** (2 * abs(a))
        z *= ((1 + sp.I * y) if b >= 0 else (1 - sp.I * y)) ** (2 * abs(b))
        real = sp.expand_complex(z).as_real_imag()[0]
        total += weight * real * (1 + x*x) ** (powers[0] - abs(a)) * (1 + y*y) ** (powers[1] - abs(b))
    return sp.Poly(total, x, y, domain=sp.ZZ)


# The equal distances of fixed rank two give A(x)*y^2 = B(x).
B = as_poly(4 * x*x * (1 - x*x)**2)
A = as_poly((1 + x*x)**3) - B
ZERO = as_poly(0)
ONE = as_poly(1)


def reduce_y(poly):
    """Return a pair p,q for A^2*poly = p + q*y on the rank-two curve."""
    terms = [ZERO, ZERO]
    for (i, j), value in poly.terms():
        exponent = j // 2
        assert exponent <= 2
        terms[j % 2] += as_poly(value * x**i) * A**(2 - exponent) * B**exponent
    return tuple(terms)


def add(*pairs):
    return tuple(sum((pair[i] for pair in pairs), ZERO) for i in range(2))


def negative(pair):
    return -pair[0], -pair[1]


def multiply(v, w):
    """A times the product, with y^2 replaced by B/A."""
    return A*v[0]*w[0] + B*v[1]*w[1], A*(v[0]*w[1] + v[1]*w[0])


def triple(a, b, c):
    return multiply(multiply(a, b), c)


def necessary_polynomial(pair):
    """If p+q*y=0 on the curve, then A*p^2-B*q^2=0."""
    p = A * pair[0]**2 - B * pair[1]**2
    if p.is_zero:
        return p
    p = p.sqf_part()
    # These factors do not vanish on the open interval 0 < x < 1/4.
    removable = as_poly(x * (4*x - 1) * (1+x*x)) * A
    return p.exquo(p.gcd(removable)).primitive()[1]


@lru_cache(None)
def has_root(p):
    if p.is_zero:
        return True
    return p.degree() > 0 and p.count_roots(0, UPPER_X) > 0


def eliminate(row):
    assert A.eval(0) > 0 and A.count_roots(0, UPPER_X) == 0
    forms = path_forms(row)
    same = defaultdict(list)
    for pair, form in sorted(forms.items()):
        same[form].append(pair)
    groups = list(same.items())
    bounds = {
        (i, j): tuple(map(int, row["ranks"][2*(6*i+j-1):2*(6*i+j)]))
        for i in range(SITE_COUNT) for j in range(1, 7)
    }
    ranges = [range(max(bounds[k][0] for k in pairs), min(bounds[k][1] for k in pairs)+1)
              for _, pairs in groups]
    powers = [max(abs(angle[k]) for f, _ in groups for angle, c in f) for k in (0, 1)]
    lengths = [numerator(f, powers) for f, _ in groups]
    assert powers == [4, 2]
    assert list(ranges[2]) == list(ranges[6]) == [2]
    # Verify that the required equality forces the substitution, including the
    # exact nonvanishing multiplier removed from its squared-length equation.
    eq = (lengths[2] - lengths[6]).as_expr()
    assert sp.expand(eq + 4*(1+x*x)*(1+y*y)*(A.as_expr()*y*y-B.as_expr())) == 0
    length = [reduce_y(p) for p in lengths]
    common = ZERO
    for p, q in length:
        common = common.gcd(p).gcd(q)
    assert common.count_roots(0, UPPER_X) == 0
    length = [(p.exquo(common), q.exquo(common)) for p, q in length]

    @lru_cache(None)
    def gram_polynomial(indices):
        # Doubled Gram matrix for three vectors in a plane. Its determinant
        # vanishes. Six incoming lengths follow lexicographic point-pair order.
        a, b, c, d, e, f = [length[i] for i in indices]
        u, v, w = add(a,b,negative(d)), add(a,c,negative(e)), add(b,c,negative(f))
        aa, bb, cc = add(a,a), add(b,b), add(c,c)
        det = add(triple(aa,bb,cc), triple(u,v,w), triple(u,v,w),
                  negative(triple(aa,w,w)), negative(triple(bb,v,v)), negative(triple(cc,u,u)))
        return necessary_polynomial(det)

    reports = []
    for ranks in itertools.product(*ranges):
        rep, fixed = {}, bounds.copy()
        for index, ((_, pairs), rank) in enumerate(zip(groups, ranks)):
            rep.setdefault(rank, index)
            for k in pairs:
                fixed[k] = (rank, rank)
        constraints = []
        common_root = ZERO
        for i, j in itertools.combinations(range(len(ranks)), 2):
            if ranks[i] != ranks[j]:
                continue
            p = necessary_polynomial(add(length[i],negative(length[j])))
            if p.is_zero:
                continue
            common_root = common_root.gcd(p)
            constraints.append(["equal", i, j, int(common_root.degree())])
            if not has_root(common_root):
                break
        quartets = []
        if has_root(common_root):
            for quartet in itertools.combinations(range(SITE_COUNT), 4):
                keys = [cyclic_pair(i,j) for i,j in itertools.combinations(quartet,2)]
                intervals = [range(fixed[k][0], fixed[k][1]+1) for k in keys]
                size = math.prod(map(len, intervals))
                if size > 32 or all(k in forms for k in keys):
                    continue
                if all(rank in rep for interval in intervals for rank in interval):
                    quartets.append((size, quartet, intervals))
            for _, quartet, intervals in sorted(quartets):
                # A realization can choose any one compatible tuple. LCM gives
                # the union of the possible root sets for this quartet.
                union = ONE
                for option in itertools.product(*intervals):
                    p = gram_polynomial(tuple(rep[k] for k in option))
                    if p.is_zero:
                        union = ZERO
                        break
                    union = union.lcm(p)
                updated = common_root.gcd(union)
                if updated == common_root:
                    continue
                common_root = updated
                constraints.append(["gram", list(quartet), int(common_root.degree())])
                if not has_root(common_root):
                    break
        reports.append({"ranks": list(ranks), "excluded": not has_root(common_root),
                        "certificate": constraints})
    assert len(reports) == 12 and all(r["excluded"] for r in reports)
    return reports


if __name__ == "__main__":
    raw = Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == PREDECESSOR_SHA256
    row, = [r for r in json.loads(raw) if r.get("unresolved")]
    assert row["word"] == "0110100110220" and row["J"] == [0,1,4] and row["mask"] == 19
    print(json.dumps(eliminate(row), indent=2))
