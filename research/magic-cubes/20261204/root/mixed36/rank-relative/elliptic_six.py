"""Six independent classes on the elliptic quotient; primitive rank test on finite twists."""
from math import isqrt
from fractions import Fraction
import json

D,E,F=721,35929,35208
N=D*E*F
points=[]
m=1
while m**3<=4*N:
    disc=3*m*(4*N-m**3)
    if isqrt(disc)**2==disc:
        U=Fraction(12*N,m)
        V=Fraction(12*N*isqrt(disc),m*m)
        assert V**2==U**3-432*N*N
        points.append((m,U))
    m+=1
tests=[(17,11),(29,19),(37,11),(37,27),(41,6),(53,48)]
rows=[]
basis={}
for p,e in tests:
    assert (6*N)%p and (e**3-432*N*N)%p==0
    bits=[]
    for m,U in points:
        q=U-e
        a=q.numerator*pow(q.denominator,-1,p)%p
        assert a
        bits.append(int(pow(a,(p-1)//2,p)==p-1))
    row=int(''.join(map(str,bits)),2)
    while row:
        i=row.bit_length()-1
        if i not in basis:
            basis[i]=row
            break
        row^=basis[i]
    rows.append(bits)
assert len(basis)==6
# 432 N² has valuation 2 at 7, so the cubic has no rational 2-torsion.
assert N%7==0 and N%49
primitive=[]
for m,e,f in [(5208,5,51),(342,29,37)]:
    p=67
    assert e!=f and (e**3-f**3)%p==0
    assert (4*N*e**9-m**3)%p==(4*N*f**9-m**3)%p==0
    assert pow((1-e)*(1-f)%p,(p-1)//2,p)==p-1
    primitive.append([m,p,e,f])
print(json.dumps({'N':N,'integral_M':[m for m,_ in points],
       'tests':tests,'signature_rows':rows,'elliptic_rank_lower_bound':len(basis),
       'nonzero_primitive_classes_on_finite_twists':primitive},indent=2))
