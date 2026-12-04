"""Independent polynomial-basis F_13^2 counts for the last Picard CM mark."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import hashlib
import json

p=13
# 2 is nonsquare modulo13; use a+b*z with z^2=2, and no author field code.
assert pow(2,(p-1)//2,p)==p-1
def add(x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
def neg(x):return ((-x[0])%p,(-x[1])%p)
def mul(x,y):return ((x[0]*y[0]+2*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
def power(x,n):
    r=(1,0)
    while n:
        if n&1:r=mul(r,x)
        x=mul(x,x);n>>=1
    return r
elements=[(a,b) for a in range(p) for b in range(p)]
cubes=Counter(power(x,3) for x in elements)
squares=Counter(power(x,2) for x in elements)
mark=Fraction(-15625,48384)
b=Fraction(1,1-mark)
c=1-b
def reduce(z):return (z.numerator*pow(z.denominator,-1,p)%p,0)
bf,cf=reduce(b),reduce(c)
assert bf==(5,0) and cf==(9,0)
count2=1+sum(cubes[add(add(power(x,4),mul((2,0),power(x,2))),bf)] for x in elements)
ce2=1+sum(squares[add(power(x,3),cf)] for x in elements)
base=[(a,0) for a in range(p)]
base_cubes=Counter(power(x,3) for x in base)
base_squares=Counter(power(x,2) for x in base)
count1=1+sum(base_cubes[add(add(power(x,4),mul((2,0),power(x,2))),bf)] for x in base)
ce1=1+sum(base_squares[add(power(x,3),cf)] for x in base)
ae=p+1-ce1
ap=p+1-count1-ae
bp=(ap*ap-(p*p+1-count2-(ae*ae-2*p)))//2
assert (count1,count2,ce1,ce2)==(18,170,21,147)
assert (ae,ap,bp)==(-7,3,16)
possible=[v*(ap-v)+2*p for v in [ae,-ae]]
assert bp not in possible
table_marks=[Fraction(256,135),Fraction(135,256),Fraction(-48384,15625),mark]
squareclasses=[]
for j in table_marks:
    z=1-Fraction(1,1-j)
    n=z.numerator*z.denominator
    sign=-1 if n<0 else 1;n=abs(n)
    d=2
    while d*d<=n:
        while n%(d*d)==0:n//=d*d
        d+=1
    squareclasses.append(sign*n)
assert squareclasses==[1,-15,21,1]
receipt={'status':'exact independent counts passed','prime':p,'quadratic_field_model':'z^2=2',
    'mark':str(mark),'b':str(b),'c':str(c),'curve_counts':[count1,count2],
    'elliptic_counts':[ce1,ce2],'elliptic_trace':ae,'prym_trace':ap,'prym_middle_coefficient':bp,
    'prym_frobenius_coefficients':[1,-ap,bp,-p*ap,p*p],
    'middle_coefficients_if_quadratic_twist_quotient':possible,
    'four_mark_even_coefficient_squareclasses':squareclasses,
    'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'scope':'exceptional-mark Q-isogeny exclusion; no full cube-grid conclusion'}
Path(__file__).with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
