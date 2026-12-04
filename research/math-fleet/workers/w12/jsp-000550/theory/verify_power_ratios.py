"""Independent finite-range check for the proper-power Runge receipt.

Explicit polynomial parts are in descending degree order skipping odd gaps.
All product matches up to each proven cutoff are recomputed by dictionary
lookup using direct multiplication (no recurrence or two-pointer sweep).
"""
from fractions import Fraction as F
from json import loads
from math import lcm, prod
from pathlib import Path


POLY_PART = {
    (9,3): [1,-10],
    (10,2): [1,F(-165,2),F(7887,8)],
    (15,3): [1,F(-140,3),F(2786,9)],
    (16,2): [1,-340,31926,-862580,-2167279],
    (18,3): [1,-323,20995,-303297],
}


def monomial_coeffs(samples):
    """Exact Newton interpolation at the consecutive integers 0,...,d."""
    coeff = [F(0)]*len(samples)
    differences = list(samples)
    basis = [F(1)]
    for j in range(len(samples)):
        for i, v in enumerate(basis):
            coeff[i] += differences[0]*v
        differences = [v-u for u,v in zip(differences,differences[1:])]
        basis = [F(u-j*v,j+1) for u,v in zip([0]+basis,basis+[0])]
    while not coeff[-1]:
        coeff.pop()
    return coeff


def check(r):
    k,h,a,b = [r[key] for key in ('k','h','a','b')]
    aa = next(v for v in range(1,a+1) if v**h==a)
    bb = next(v for v in range(1,b+1) if v**h==b)
    center0 = (k+1)//2 if k%2 else k+1
    step = 1 if k%2 else 2
    offsets = [step*i-center0 for i in range(1,k+1)]
    gp = POLY_PART[k,h]
    s = k//h
    f = lambda z: prod(z+j for j in offsets)
    g = lambda z: sum(v*z**(s-2*j) for j,v in enumerate(gp))
    x = r['first_impossible_center']
    eps = F(r['epsilon'])
    fc,gc,rc = [monomial_coeffs([p(i) for i in range(k+1)])
                for p in (f,g,lambda z:g(z)**h-f(z))]
    for cs in (fc,gc,rc):
        assert sum(abs(v)*x**i for i,v in enumerate(cs[:-1])) <= eps*abs(cs[-1])*x**(len(cs)-1)
    assert (len(fc)-1,len(gc)-1) == (k,s) and fc[-1]==gc[-1]==1
    t = k-s-len(rc)+1
    assert t == r['decay_power'] > 0
    den = lcm(*(c.denominator for c in gc))
    up = abs(rc[-1])*(1+eps)/(h*(1-eps)**(h-1))
    low = abs(rc[-1])*(1-eps)/(h*(1+eps)**(h-1))
    assert x**t>=den*bb*up and aa*up<bb*low
    assert up==F(r['cplus']) and low==F(r['cminus'])
    stop = r['first_omitted_n']
    assert center0+step*(stop-1)<x<=center0+step*stop
    by_product = {b*prod(range(n+1,n+k+1)): n for n in range(stop)}
    max_product = max(by_product)
    pairs = []
    for m in range(1, bb*(stop+k)+1):
        pm = a*prod(range(m+1,m+k+1))
        if pm>max_product:
            break
        if pm in by_product:
            pairs.append((by_product[pm],m))
    else:
        raise AssertionError('Did not finish monotone product stream')
    assert pairs == [(t['n'],t['m']) for t in r['product_equation_solutions']]
    for n,m in pairs:
        assert m-n<k and lcm(*range(n+1,n+k+1))==lcm(*range(m+1,m+k+1))
    return (k,b,a,stop,pairs)


if __name__ == '__main__':
    records = loads(Path(__file__).with_name('runge_power_ratios.json').read_text())
    for record in records:
        print(*check(record))
