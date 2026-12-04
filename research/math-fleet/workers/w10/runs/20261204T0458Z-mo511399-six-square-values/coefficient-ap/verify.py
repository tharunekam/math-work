from pathlib import Path
from math import gcd,prod,isqrt
from fractions import Fraction as F
import json
import sympy as s
from sections import add,x3plus2,u
D=Path(__file__).resolve().parent
b,d=s.symbols('b d');a=[b-d,b,b+d];p=(s.Integer(0),s.Integer(1))
x=add(p,add(p,p,a),a)[0]
expected=8*b*(4*d*d-b*b)/(4*d*d-3*b*b)**2
assert s.cancel(x-expected)==0
a=[(4*u*u-1)/7,(18*u*u-1)/7,(32*u*u-1)/7];q=(s.Integer(7),48*u**3)
assert s.expand(s.prod(1+c*q[0] for c in a)-q[1]**2)==0
lift=x3plus2(a,p,q);assert lift.subs(u,3)==72240
N,H=s.fraction(lift);shift=s.Poly((H-N).subs(u,u+7),u)
assert all(c>0 for c in shift.all_coeffs());assert s.denom(lift.subs(u,4))>1
abc=[5,23,41];cases=[]
for n in [7,72240]:
    factors=[c*n+1 for c in abc];y=isqrt(prod(factors));assert y*y==prod(factors)
    cases.append(dict(x=n,factors=factors,y=y))
lift0=json.loads((D/'anchor-gaps.json').read_text());assert lift0['models'][1]==dict(abc=abc,x=[7,72240])
Pmax=400;primitive=0;tested=0;hits=[]
for i in range(2,Pmax+1):
    for j in range(1,i):
        if gcd(i,j)>1 or (i+j)%2==0:continue
        primitive+=1;m,n=i*i-j*j,2*i*j;w=i*i+j*j
        for leg in [abs(m*m-n*n),2*m*n]:
            tested+=1
            if (w*w-1)%leg==0:
                k=(w*w-1)//leg
                if k>=2:hits.append((i,j,k,leg))
assert hits==[]
report=dict(positive_witnesses=cases,generic_input_7_coefficients=list(map(str,a)),source_3P_plus_2Q_x=str(lift),
    numerator_denominator_gap_shift_u_plus_7_all_coefficients_positive=True,gap_shift_coefficients=list(map(str,shift.all_coeffs())),
    even_and_odd_consecutive_pilot=dict(primitive_parameter_bound=Pmax,primitive_triangles=primitive,legs_tested=tested,hits=hits),
    general_3P_x=str(expected))
(D/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
