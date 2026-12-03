"""Failure of the stronger polydisk version, with all death-count>0 marks zero."""
from fractions import Fraction
from math import comb
from trace_routh import routh_signs


def boundary_polynomial(k):
    # Reach birth count i before the first death with probability prod_{a<i}(k-a)/k.
    reach = [Fraction(1)]
    for i in range(1,k):
        reach.append(reach[-1]*(k-i)/k)
    # First death at i leaves k-i unvisited, marked boundary states.
    return [sum((-1)**r * comb(k-i,r) * reach[i-1] * i/k
                for i in range(1,k+1)) for r in range(k)]


def cayley_coefficients(p):
    d = len(p)-1
    return [sum(p[r]*sum((-1)**(r-l)*comb(r,l)*comb(d-r,j-l)
                         for l in range(max(0,j-d+r), min(r,j)+1)) for r in range(d+1))
            for j in range(d+1)]


if __name__ == '__main__':
    p = boundary_polynomial(12)
    signs = routh_signs(cayley_coefficients(p))
    count = sum(a != b for a,b in zip(signs,signs[1:]))
    print('k=m=n=12; only no-death boundary states marked by u')
    print('Cayley Routh signs:',signs)
    print('strict open-disk zeros counted with multiplicity:',count)
    assert count == 2
