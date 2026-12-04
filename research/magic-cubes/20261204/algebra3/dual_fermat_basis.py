"""Construct the full rational basis of the gap curve dual to the weighted seed."""
from fractions import Fraction as F
from pathlib import Path
from sympy import integer_nthroot
root=Path(__file__).resolve().parent.parent
def root3(z):
 a,p=integer_nthroot(abs(z.numerator),3);b,q=integer_nthroot(z.denominator,3);assert p and q
 return F(a if z>=0 else -a,b)
rows=(root/'highrank/seed_3367_kernel.txt').read_text().splitlines()
D=F(rows[0]); d=4222483867;c=F(6,35929);assert D==c**3*d
for idx,row in enumerate(rows[4:]):
 x,y=map(F,row.split())
 a=root3((y+4*D)/(8*c**3));b=root3((y-4*D)/(8*c**3))
 assert a**3-b**3==d and (4*c**2*a*b,4*c**3*(a**3+b**3))==(x,y)
 print(idx+1,a,b)
