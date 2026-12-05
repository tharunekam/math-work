"""Reproduce the sign change at the first interior pivot of the physical transform."""
from fractions import Fraction as Q
from math import factorial, prod
from functools import lru_cache


def residue(k, m, n):
    # F(u)=E exp((mn/k)u C).  J(u) is the product of the k top (d=0)
    # and k-1 last-row (s=k,d>0) reciprocal factors of the matching queue.
    # S(t)=F(1-t/k^2)/(p J(1-t/k^2)), p=k!/k^k.
    b = n-k
    states = [(s,d) for s in range(1,k+1) for d in range(s)]
    c = {(s,d): Q(m*n*(s-d), k*(m-d)*(b+s)) for s,d in states}
    u = 1/c[k-1,1]
    t = k*k*(1-u)
    interior = [v for v in states if v[0]<k and v[1]>0]
    assert sum(c[v]*u==1 for v in interior)==1
    assert all(c[v]*u<1 for v in interior if v!=(k-1,1))
    # Clear all holding factors by summing probabilities over exact paths.
    # At the pivot, omit the singular factor on visited paths naturally.
    @lru_cache(None)
    def walk(s,d,mask):
        if s>k:
            return prod(1-c[v]*u for i,v in enumerate(states) if not(mask>>i&1))
        if s==d:
            return walk(s+1,d,mask)
        mask |= 1<<states.index((s,d))
        pdeath = Q(s-d,m-d)
        result = pdeath*walk(s,d+1,mask)
        if pdeath<1:
            result += (1-pdeath)*walk(s+1,d,mask)
        return result
    P = walk(1,0,0)
    p = Q(factorial(k),k**k)
    Dprime = c[k-1,1]/k**2 * prod(1-c[v]*u for v in interior if v!=(k-1,1))
    return t,P/(p*Dprime)


if __name__=='__main__':
    target = (7,120,8)
    res = residue(*target)
    assert res==(Q(-50519,4800),Q(557445387812443438119602769139,951873639642865808179200000000000000))
    assert res==residue(7,8,120)
    assert residue(7,7,7)[1]<0 and residue(7,17,8)[1]<0
    print(target, 't_pole, residue', *res)
    print('transpose exact; negative comparison residues at (7,7,7) and (7,17,8)')
