"""Real-unit-circle necessary filter for a rational polynomial on the split phase t.

A real Euclidean site gives t conjugate(t) = L, where L is a conjugate of
the long squared chord of a unit-circumradius regular pentagon.
"""
from flint import fmpz_poly
import json,sys

def possible(coefficients):
    f=fmpz_poly(coefficients)
    n=f.degree()
    a,b=[0]*(n+1),[0]*(n+1)
    u,v=1,0
    for i,c in enumerate(coefficients):
        a[n-i],b[n-i]=c*u,c*v
        u,v=-5*v,u+5*v
    a,b=fmpz_poly(a),fmpz_poly(b)
    return not ((a*a+5*a*b+5*b*b)%f)

def filter_real(d):
    return dict(generic_eight=[q for q in d['after_observer_checks'] if possible(q['t'])],
        potential_palette_collisions=[f for f in d['palette_exceptions'] if possible(f)],
        generic_count_before=len(d['after_observer_checks']),exception_count_before=len(d['palette_exceptions']))
if __name__=='__main__':
    print(json.dumps(filter_real(json.load(open(sys.argv[1]))),separators=(',',':')))
