"""Compare the first two analytic residuals with two exact chord-law derivatives."""
import json
import sys
from itertools import product
from conic_log_jet import lift, s2
from eliminate_conic_tails import basis, s3
from verify_conic_log_jet import at_infinity, derivative, scalar, t, s, w, word_point


def verify(v):
    L,U,V,W=[sum((n*row[j] for n,row in zip(v,basis)),lift(0)) for j in range(4)]
    if L.is_zero():
        return False
    polar=1/L**2
    first=3*U**2/L**4-2*V/L**3-lift(1)/36+L**2/15-polar.b*s2
    second=(-4*U**3/L**5+6*U*V/L**4-2*W/L**3-lift(5)/432
            +2*L*U/15-L**2/180-2*L**4/189-polar.b*s3)
    x=word_point(*v)[0]
    curve=x-scalar(polar.a)*t-scalar(polar.b)*s
    dw=derivative(w)
    d1=derivative(curve)/dw
    assert (at_infinity(d1)-first).is_zero(),v
    assert (at_infinity(derivative(d1)/dw)/2-second).is_zero(),v
    return True


R=int(sys.argv[1])
total=0
for v in product(range(-R,R+1),repeat=3):
    if sum(map(abs,v))>R or not any(v) or next(a for a in v if a)<0:
        continue
    total+=int(verify(v))
print(json.dumps(dict(radius=R,exact_first_and_second_chord_derivatives=total),indent=2))
