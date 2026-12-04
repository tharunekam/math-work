"""Rational native height, Gram and bounded-index certificates at ratios 6 and 12."""
from ast import literal_eval
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path
import json
import sys
from sympy import Matrix, eye, Rational

r=int(sys.argv[1]);assert r in (6,12)
d=Path(__file__).resolve().parent.parent/f"ratio{r}-arch"
L=2*sum((F(1,(2*j+1)*3**(2*j+1)) for j in range(24)),F())
U=L+F(9,4*49*3**49)
upper,lower,pole,control={6:(9,10,30,18),12:(10,13,34,20)}[r]
maxnorm=max(json.loads((d/'duplication.json').read_text())['one_norms'])
assert sum(F((3*upper)**j,factorial(j)) for j in range(120))>maxnorm
poles=[literal_eval(l.removeprefix('ASYMPTOTIC POLE '))for l in (d/'pole.txt').read_text().splitlines()]
assert poles[-1][0]==5 and (poles[-1][1]*U+upper)/256<pole
data={}
for l in (d/'height_bits.txt').read_text().splitlines():
    i,j,b=literal_eval(l.removeprefix('HEIGHT BIT '))
    data[i,j]=((b*L-lower)/16384,((b+1)*U+upper)/16384)
rows=range(1,7);bounds={}
for i in rows:
    assert 4*data[i,i][1]<control
    for j in range(i,7):
        if i==j:
            bounds[i,j]=data[i,i]
        else:
            lo=(data[i,j][0]-data[i,i][1]-data[j,j][1])/2
            hi=(data[i,j][1]-data[i,i][0]-data[j,j][0])/2
            bounds[i,j]=bounds[j,i]=(lo,hi)
mid=Matrix([[sum(bounds[i,j])/2 for j in rows] for i in rows])
radius=max(sum((bounds[i,j][1]-bounds[i,j][0])/2 for j in rows)for i in rows)
test=mid-(Rational(1,20)+radius)*eye(6)
assert all(test[:i,:i].det()>0 for i in rows)
f=lambda x:x*(x*x-1)*(x*x-4)
small=[(x,y)for x in range(3,100)for y in range(x+1,2*x)if f(y)==r*f(x)]
info=dict(coefficient=r,duplication_max_norm=maxnorm,canonical_minus_kummer_upper=upper,kummer_minus_canonical_upper=lower,
    twice_pole_height_lt=pole,twice_control_heights_lt=control,least_gram_eigenvalue_gt='1/20',small=small)
if r==12:
    basis=Matrix([[-1,-1,0,0,0,1],[0,1,0,0,0,0],[-1,-1,0,1,0,0],[1,0,0,0,0,0],[0,0,1,1,0,-1],[-1,-2,0,0,1,0]]).T
    assert basis.det()==1
    for sg in product([-1,1],repeat=6):
        q=list(map(int,basis*Matrix(sg)))
        upper_corner=sum(q[i-1]*q[j-1]*bounds[i,j][int(q[i-1]*q[j-1]>=0)] for i in rows for j in rows)/4
        assert upper_corner<F(7,2)
    # exp(16.5)<15,000,000 by positive Taylor series with geometric tail.
    t=F(33,2); N=100
    assert sum(t**j/factorial(j) for j in range(N))+t**N/factorial(N)/(1-t/(N+1))<15000000
    assert 2*(2*15000000+1)**4<10**31
    info.update(rounded_height_lt='7/2',index_upper_strict_power10=31)
print(json.dumps(info,indent=2))
