"""Count points by enumerating all affine pairs, and apply the five map identities."""
from fractions import Fraction as F
from math import prod
from sympy import factorint
from moving_edges import d,bases
A,B,C=39331,980317,191611
assert prod((A,B,C))==d
def tr(co,p):
    return p-sum((y*y-x*x*x-co)%p==0 for x in range(p) for y in range(p))
rows=[[tr(b,p) for b in [-432*A*A,-432*B*B,-432*C*C,16*d*d]] for p in (19,43,61)]
assert rows==[[-7,-7,-1,-1],[5,-13,-13,-13],[-13,-13,-13,-1]]
assert len(set(zip(*rows)))==4
for p,row in zip((19,43,61),rows):print('good prime',p,'Frobenius traces',*row)
for x,y,z in [(81,145,300),(456,460,495)]:
    from weighted_completion_verify import rc
    r,s=F(y,x),F(z,x)
    u,v,w=[rc(q) for q in ((r**3-1)/A,(s**3-1)/B,(s**3-r**3)/C)]
    h=(s**3-r**3)/(s**3-1);k=h/r**3
    assert h*(1-h)==d*(u*w/(B*v*v))**3 and k*(1-k)==h*(1-h)*s**3/r**6
    assert 8*d*(k-h)==-8*(A*C)**2*(u*w/(r*v))**3
    assert rc(8*d*h/(8*A*C*C)) and rc(8*d*k/(8*A*C*C))
    print('five maps verified at column',x,y,z,'weighted b-coordinates',h,k)
print('prime supports ABC',list(map(factorint,[A,B,C])))
