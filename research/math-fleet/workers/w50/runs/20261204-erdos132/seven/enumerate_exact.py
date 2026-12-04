"""Exact characteristic-zero enumeration after the four-anchor reduction.

Run with Python 3 and SymPy. Every norm identity below is in Q(x)[Y].
Each surviving irreducible f represents all roots of f, with no numerical tests.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from sympy import QQ, sqrt
from sympy.polys.rings import ring


def enumerate_triangle(R, y, x, anchor):
    values = [R(1), x, y]
    a, b, c = [values[i] for i in anchor]
    g = a+b-c
    det = 4*a*b-g*g
    assert det
    def norm(v, w):
        return (b*v*v-g*v*w+a*w*w).exquo(det)
    coordinates = {}
    equations = {}
    for code in product(range(3), repeat=3):
        d, e, f = [values[i] for i in code]
        v, w = d+a-e, d+b-f
        coordinates[code] = (v, w)
        equations[code] = norm(v,w)-d
    def dist(i, j):
        v, w = coordinates[i]
        s, t = coordinates[j]
        return norm(v-s,w-t)
    seeds = {eq for eq in equations.values() if eq.degree() > 0}
    # If no extension site sees Y at any anchor, one extension pair realizes Y.
    constant_codes = [i for i, eq in equations.items() if 2 not in i and not eq]
    seeds.update(y-dist(i,j) for i,j in combinations(constant_codes,2))
    factors = {h.monic() for s in seeds for h, _ in s.factor_list()[1]}
    # y=0,1,x cannot realize a third distinct positive distance.
    factors.difference_update([y,y-1,y-x])
    answers = Counter()
    feasible = 0
    for h in sorted(factors,key=str):
        codes = [i for i, eq in equations.items() if not eq % h]
        if len(codes)<4: continue
        colors = {}
        vals = [v%h for v in values]
        for i, j in combinations(codes,2):
            d = dist(i,j)%h
            if d in vals: colors[i,j] = vals.index(d)
        for four in combinations(codes,4):
            pairs = list(combinations(four,2))
            if not all(ij in colors for ij in pairs): continue
            counts = Counter(anchor)
            for i in four: counts.update(i)
            counts.update(colors[ij] for ij in pairs)
            spectrum = tuple(counts[t] for t in range(3))
            assert sum(spectrum)==21
            answers[spectrum] += 1
            if counts[0]>=8 and counts[1]>=8 and 1<=counts[2]<=5:
                raise AssertionError((anchor, h, four, spectrum))
        feasible += 1
    return len(factors), feasible, dict(sorted(answers.items()))


def main():
    for X, generator in [(2,None),(3,None),(2+sqrt(3),sqrt(3)),((3+sqrt(5))/2,sqrt(5))]:
        K = QQ if generator is None else QQ.algebraic_field(generator)
        R,y=ring('y',K)
        x=R(X) if not generator else R(K.from_sympy(X))
        for anchor in combinations_with_replacement(range(2),3):
            fs, viable, ans=enumerate_triangle(R,y,x,anchor)
            print(f'x={X}, triangle={anchor}, irreducibles={fs}, >=4 codes={viable}, spectra={ans}',flush=True)
    print('No case with both frequent colors has a seven-point realization.')

if __name__=='__main__':
    main()
