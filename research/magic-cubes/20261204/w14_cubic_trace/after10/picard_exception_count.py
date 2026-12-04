"""Good-reduction test at 13 for marked invariant -15625/48384."""
from fractions import Fraction
from picard_inert import count

p=13
mark=Fraction(-15625,48384)
b=pow(1-mark.numerator*pow(mark.denominator,-1,p),-1,p)
c=(1-b)%p
ce=1+sum((y*y-x**3-c)%p==0 for x in range(p) for y in range(p))
c1=1+sum((y**3-x**4-2*x*x-b)%p==0 for x in range(p) for y in range(p))
c2=count(p,mark)
ae=p+1-ce
ap=p+1-c1-ae
bp=(ap*ap-(p**2+1-c2-(ae*ae-2*p)))//2
print("b,c modulo 13",b,c,"#E, #C, #C over F169",ce,c1,c2,"tr E, tr P, mid P",ae,ap,bp)
assert (ae,ap,bp)==(-7,3,16)
for v in (ae,-ae):
    assert v*(ap-v)+2*p!=bp
