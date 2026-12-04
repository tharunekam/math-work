"""Isolate the sharp uniform rank-four disk, with an exact derivative enclosure."""
from math import factorial,comb,gcd
from functools import reduce
from fractions import Fraction as F
import json
from check_rank4_bridge import actual
from check_real_radius import certificate

def poly_value(p,x):return sum(b*x**i for i,b in enumerate(p))
def fmt(x):return str(x.numerator)+'/'+str(x.denominator)
def main():
    P,*_=actual()
    assert all(0<=i+k-4<=6 and 0<=j+k-4<=6 and 0<=k<=6 for i,j,k in P)
    # Primitive square polynomial evaluated at z=4*lambda.
    sq=[0]*7
    for (i,j,k),v in P.items():sq[k]+=int(v)*4**(i+j+k)
    g=reduce(gcd,sq)
    sq=[x//g for x in sq]
    lo=F(43,40);hi=F(431,400)
    assert poly_value(sq,lo)>0 and poly_value(sq,hi)<0
    deriv=[k*sq[k] for k in range(1,7)]
    # Shift the derivative to the left endpoint; bound its positive tail.
    ds=[sum(b*comb(k,j)*lo**(k-j) for k,b in enumerate(deriv) if k>=j) for j in range(6)]
    derivative_upper=ds[0]+sum(abs(ds[j])*(hi-lo)**j for j in range(1,6))
    assert derivative_upper<0
    # A single coefficientwise derivative majorant for the seven pivots.
    # Absolute tilted coefficient mass at lambda=2, M=N=1 (so m=n=5).
    # ||(s-1)^k(s+1)^(6-k)||_1 <= 2^6, including summation over ALL s coefficients.
    T=2**6*sum(abs(int(v))*4**(6-k)*2**k*5**(i+j+2*k-8) for (i,j,k),v in P.items())
    assert isinstance(T,int) and T>=1
    L=36*factorial(6)*T**6
    orig=(lo,hi)
    # Keep the lower endpoint p/q strictly below the root. High precision is
    # chosen from the deterministic derivative cap, not a floating estimate.
    while (hi-lo)*L>F(1,16):
        mid=(lo+hi)/2; val=poly_value(sq,mid)
        assert val
        if val>0:lo=mid
        else:hi=mid
    assert 0<(hi-lo)*L<=F(1,16)
    piv,content=certificate(lo.numerator,lo.denominator,True)
    rows=[]
    for i,G in enumerate(piv):
        degree=6*(i or 1)
        # Uniform full support: each pivot lies in [0,degree]^2, and at
        # this endpoint has all (degree+1)^2 coefficients. Hence there are
        # no omitted monomials that could enter the interval with either sign.
        assert max(a for a,b in G)<=degree and max(b for a,b in G)<=degree
        assert len(G)==(degree+1)**2
        coeffs=[int(v) for (a,b),v in G.items() if i or a or b]
        factor=F(content,lo.denominator**6)**(i or 1)
        least=min(coeffs)*factor
        assert least>(hi-lo)*L
        rows.append({'pivot':i,'exact_terms':len(G),'covered_terms':len(coeffs),
             'lower_point_minimum_gt_one':least>1,
             'lower_point_minimum_gt_derivative_cap_times_width':True})
    return {'square_primitive_low_to_high':sq,'initial_interval':[fmt(x) for x in orig],
      'derivative_upper_on_initial_interval':fmt(derivative_upper),
      'isolator_lower':fmt(lo),'isolator_upper':fmt(hi),'uniform_derivative_bound':str(L),
      'weighted_absolute_coefficient_mass_bound':str(T),
      'last_bit_interval_times_bound_at_most':'1/16',
      'positivity_checks':rows,'interpretation':'Strict positive coefficient functions throughout this real isolating interval for all six Hurwitz minors and every nonconstant monomial of the Cayley leading coefficient. Its exceptional constant vanishes at the unique square root, and is strictly positive immediately below it.',
      'lean_status':'No Lean verifier for this certificate yet.'}
if __name__=='__main__':print(json.dumps(main(),indent=2))
