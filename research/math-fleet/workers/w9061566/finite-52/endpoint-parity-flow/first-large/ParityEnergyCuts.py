"""Parity-resolved ordered energy, including exact linear rows for the finite LP model."""
from collections import Counter
from itertools import combinations
import json


def tag_row(model, tag):
    """Return (integer coefficients, upper bound, scale), using the earlier IntegerModel layout."""
    kind, q = tag
    if kind not in ('odd_sum_energy', 'even_sum_energy') or type(q) is not int:
        raise ValueError(tag)
    k = model.k
    N = len(model.d)-1
    rhs = 2*(N//2)*q*(q+1)
    terms = [(a,(2*q+1)*(k-1)*(1 if a%2==0 else -1)) for a in range(N+1)]
    if kind == 'odd_sum_energy':
        terms.extend((j,r*(r-2)) for s,site in enumerate(model.sites) if s%2==1 for j,r in site)
        terms.extend((model.e[h],-2) for h in range(2,N+1,2))
    else:
        rhs -= k*k
        for s,site in enumerate(model.sites):
            terms.extend((j,-2*r if s%2 else -r*r) for j,r in site)
        terms.extend((model.e[h],2) for h in range(1,N+1,2))
    return terms,rhs,1


def verify(T, N):
    ev = [a for a in T if a%2==0]
    od = [a for a in T if a%2]
    e,o = len(ev),len(od)
    k = e+o
    r = Counter(a+b for a in T for b in T)
    d = Counter(b-a for a,b in combinations(T,2))
    u = Counter(b-a for a,b in combinations(ev,2))
    v = Counter(b-a for a,b in combinations(od,2))
    even_h = list(range(2,N+1,2))
    skew = sum((u[h]-v[h])**2 for h in even_h)
    odd_loss = sum(x*(x-2) for s,x in r.items() if s%2)
    even_mass = sum(x*x for s,x in r.items() if not s%2)
    assert odd_loss==8*sum(u[h]*v[h] for h in even_h)
    assert 2*sum(d[h]**2 for h in even_h)-odd_loss==2*skew
    assert even_mass-2*sum(d[h]**2 for h in range(1,N+1,2))==(e-o)**2+2*skew
    assert 2*sum(u[h]-v[h] for h in even_h)==(e-o)*(k-1)
    for q in range(-N-1,N+2):
        tangent=(2*q+1)*(k-1)*(e-o)-2*(N//2)*q*(q+1)
        assert odd_loss+tangent<=2*sum(d[h]**2 for h in even_h)
        assert 2*sum(d[h]**2 for h in range(1,N+1,2))+k*k-2*sum(x for s,x in r.items() if s%2)+tangent<=even_mass


if __name__=='__main__':
    N=11
    for mask in range(1<<(N+1)):
        verify([a for a in range(N+1) if mask>>a&1],N)
    print(json.dumps({'universe':[0,N],'sets':1<<(N+1),'quadratic_identities':3,
                      'tangents_per_sign_family':2*N+3,'linear_rows_checked':2*(2*N+3)*(1<<(N+1))}))
