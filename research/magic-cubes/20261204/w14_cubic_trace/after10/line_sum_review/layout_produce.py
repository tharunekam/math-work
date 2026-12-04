"""Emit integer linear witnesses on double cosets of the missing-cell stabilizer."""
from itertools import combinations, permutations
from math import gcd, lcm
from pathlib import Path
from sympy import Matrix


def compose(g, h):
    return tuple(g[i] for i in h)


def stabilizer():
    perms=((0,1,2),(1,0,2))
    answer=[]
    for r in perms:
        for c in perms:
            for flip in (False,True):
                answer.append(tuple((3*c[j]+r[i] if flip else 3*r[i]+c[j])
                                    for i in range(3) for j in range(3))[:-1])
    return answer


def rows(p):
    blocks=(p[3:6],p[0:8:3],p[1:8:3])
    return [[int(i in p[:3])-int(i in b) for i in range(8)] for b in blocks]


def witnesses():
    # Prefer an equality, then an arithmetic progression.
    for a,b in combinations(range(8),2):
        yield [int(i==a)-int(i==b) for i in range(8)]
    for a,b in combinations(range(8),2):
        for c in set(range(8))-{a,b}:
            yield [int(i==a)+int(i==b)-2*int(i==c) for i in range(8)]


def main():
    unit=tuple(range(8))
    H=stabilizer()
    universe=set(permutations(range(8)))
    reps=[]
    while universe:
        g=next(iter(universe))
        orbit={compose(a,compose(g,b)) for a in H for b in H}
        universe-=orbit
        reps.append(min(orbit))
    out=[]
    for g in sorted(set(reps)-{unit}):
        matrix=Matrix(rows(unit)+rows(g))
        kernel=matrix.nullspace()
        for w in witnesses():
            if all(not sum(x*y for x,y in zip(w,k)) for k in kernel):
                break
        else:
            raise ValueError(g)
        sol,parameters=matrix.T.gauss_jordan_solve(Matrix(w))
        sol=sol.subs({a:0 for a in parameters})
        den=lcm(*(int(a.q) for a in sol))
        coeff=[int(a*den) for a in sol]
        assert gcd(den,*coeff)==1
        out.append(''.join(str(i) for i in g)+' '+' '.join(str(c) for c in coeff))
    Path(__file__).with_name('layout_certificates.txt').write_text('\n'.join(out)+'\n')


if __name__=='__main__':
    main()
