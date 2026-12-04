from fractions import Fraction as Q
from itertools import combinations
from math import prod
from hashlib import sha256
from pathlib import Path
import json


def falling(x, k):
    return prod(x-j for j in range(k))


def within(m, k):
    # A balanced 4-cycle supplies a nonzero harmonic coefficient vector.
    edge = {(0, 1): 1, (1, 2): -1, (2, 3): 1, (0, 3): -1}
    values = [sum(value for (i, j), value in edge.items() if i in x and j in x)
              for x in map(set, combinations(range(m), k))]
    assert sum(values) == 0
    empirical = Q(sum(x*x for x in values), len(values) * 4)
    exact = Q(falling(k, 2)*falling(m-k, 2), falling(m, 4))
    assert empirical == exact


def cross(m, k, l):
    xs = [int(0 in x)-int(1 in x) for x in combinations(range(m), k)]
    ys = [int(0 in y)-int(1 in y) for y in combinations(range(m), l)]
    # The harmonic rectangle is a rank-one outer product on two pairs of sites.
    assert sum(xs) == 0 and sum(ys) == 0
    empirical = Q(sum(x*x for x in xs)*sum(y*y for y in ys), len(xs)*len(ys)*4)
    exact = Q(k*(m-k)*l*(m-l), (m*(m-1))**2)
    assert empirical == exact


def parameters(j):
    t = 2**(2*j)
    r = 2**20*t
    b = t*r*(2*r-1)//2
    m = b//2
    p = Q(r, b)
    rho = Q(1, 64)
    # Coefficients in the conditional mixed and constant ANOVA lower bounds.
    mixed = (1-p)/16*(1-Q(4,t*m*m))
    constant = (1-p)**2*(1-Q(2,t*m*m))
    assert mixed >= Q(1,32) and constant >= Q(1,2)
    assert (1-4*p)*(1+Q(2,r))-Q(1,32) <= Q(63,64)
    assert Q(63,64)*Q(m,m-2) <= Q(127,128)
    assert (Q(1,8*rho) * (Q(1,4)*(1-p))**2 * 2) == (1-p)**2


if __name__ == '__main__':
    w = c = 0
    for m in range(4, 11):
        for k in range(m+1):
            within(m, k)
            w += 1
            for l in range(m+1):
                cross(m, k, l)
                c += 1
    for j in [40, 41, 42, 50]:
        parameters(j)
    print(json.dumps({'within_population_examples': w, 'independent_rectangle_examples': c,
                      'exact_large_parameter_checks_j': [40,41,42,50],
                      'script_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
                      'all_checks_pass': True}, indent=2))
