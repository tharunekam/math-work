"""Enumerate single-site extension codes for the three irrational anchor orbits.

Each printed factor is a possible minimal polynomial for the third squared
length over Q(x). Polynomials are monic. Real-root filtering is unnecessary.
"""
from collections import defaultdict
from itertools import combinations, product

from sympy import QQ, sqrt
from sympy.polys.rings import ring


def analyze(x_value, generator, mask):
    field = QQ.algebraic_field(generator)
    polys, y = ring("y", field)
    x = polys(field.from_sympy(x_value))
    one = polys.one
    lengths = [one, x, y]
    a,b,d,c,e,f = [lengths[int(bit)] for bit in mask]
    s = a+b-c
    det = 4*a*b-s*s
    assert det
    def norm(v,w):
        return (b*v*v-s*v*w+a*w*w).exquo(det)
    p3,q3 = d+a-e, d+b-f
    assert norm(p3,q3) == d
    sites = defaultdict(dict)
    free = {}
    for digits in product(range(3),repeat=4):
        d0,d1,d2,d3 = [lengths[i] for i in digits]
        p, q = d0+a-d1, d0+b-d2
        common = (norm(p,q)-d0).gcd(norm(p-p3,q-q3)-d3)
        if not common:
            free[digits] = (p,q)
            continue
        for factor,_ in common.factor_list()[1]:
            h = factor.monic()
            if h not in (y,y-1,y-x):
                sites[h][digits] = (p,q)
    print("mask",mask,"ratio",x_value,"unconstrained codes",sorted(free))
    # A triple cannot lie entirely among codes that impose no y-equation.
    assert len(free) < 3
    for h, group in sorted(sites.items(),key=lambda item:str(item[0].as_expr())):
        group = group | free
        codes = sorted(group)
        cliques = []
        for triple in combinations(codes,3):
            pairs = []
            for first,second in combinations(triple,2):
                p,q = group[first]
                pp,qq = group[second]
                dist = norm(p-pp,q-qq) % h
                pairs.append(any(dist == length % h for length in lengths))
            if all(pairs):
                cliques.append(triple)
        names = [''.join(map(str,code)) for code in codes]
        print(" ",h.as_expr(),"codes",names,"compatible triples",len(cliques))
        assert not cliques


if __name__ == "__main__":
    analyze(2+sqrt(3),sqrt(3),"000011")
    analyze(2+sqrt(3),sqrt(3),"001111")
    analyze((3+sqrt(5))/2,sqrt(5),"001101")
