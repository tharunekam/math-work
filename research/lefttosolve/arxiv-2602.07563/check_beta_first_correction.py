"""Independent exact verification of the cutoff's first genuine variable-price correction.

For a suffix of length two, the only donor is the future birth. Compute the
derivative in its price perturbation by the ordered cutoff formula and compare
it with differentiation of the physical first-event recursion. All values,
including the integral of non-integer powers of q, are exact fractions.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product


def mul(p, q):
    r = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return r


def mul_all(pp):
    r = [Q(1)]
    for p in pp:
        r = mul(r, p)
    return r


def cutoff(g, n, a, incoming):
    lam = 1/(1-a)
    x = g*lam
    sites = (Q(1),)+incoming
    ell = [[1+s*a*lam, -s*a*lam] for s in sites]
    basepoly = mul([Q(1),Q(-1)],mul_all(ell))
    factor = g*(g+1)*lam**2
    flat = factor*sum(co/(x+j) for j,co in enumerate(basepoly))
    powers = [(Q(0),1/(1+lam)), (1+lam,-1/(1+lam)),
              (Q(1),-(1+a)/lam), (1+lam,(1+a)/lam),
              (Q(2),a/(lam-1)), (1+lam,-a/(lam-1))]
    correction = Q(0)
    for i, receiver in enumerate(sites):
        rest = mul_all(ell[:i]+ell[i+1:])
        correction += receiver*sum(co*weight/(x+j+power)
                                   for j,co in enumerate(rest) for power,weight in powers)
    return flat, factor*a*lam**2*correction/(n-1)


def first_event(g, n, a, incoming):
    @cache
    def go(remaining, alive):
        horizon = g+remaining-1
        den = horizon+(1-a)*alive
        arrive = go(1,alive+1) if remaining==2 else (Q(1),Q(0))
        die = go(remaining,alive-1) if alive else (Q(0),Q(0))
        value = (horizon*arrive[0]+alive*die[0])/den
        slope = ((horizon*arrive[1]+alive*die[1])+
                 (a*alive*value/(n-1) if remaining==2 else 0))/den
        return value, slope

    prob = mul_all([[1-s,s] for s in incoming])
    return tuple(sum(p*go(2,j+1)[i] for j,p in enumerate(prob)) for i in (0,1))


if __name__=="__main__":
    count = 0
    for g,n,a,incoming in product(range(1,7), range(4,10),
                                  (Q(1,8),Q(-2,5),Q(1,20),Q(-1,30)),
                                  ((),(Q(2,3),),(Q(2),Q(-1,2)),(Q(-1),Q(3,2),Q(1,3)))):
        # Pick k=2+len(incoming) when the labels stand for an actual prefix.
        if n<2+len(incoming):
            continue
        assert first_event(g,n,a,incoming)==cutoff(g,n,a,incoming)
        count += 1
    print(f"{count} exact physical flat values and first variable-price derivatives matched")
