"""Certify the five-dimensional Gram enclosure and the algebraic pole bound."""
from ast import literal_eval
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json
from sympy import Matrix, eye, Rational

d=Path(__file__).resolve().parent
L=2*sum((F(1,(2*i+1)*3**(2*i+1)) for i in range(24)),F())
U=L+F(9,4*49*3**49)
u=9
maxnorm=max(json.loads((d/'duplication.json').read_text())['one_norms'])
assert sum(F((3*u)**j,factorial(j)) for j in range(100))>maxnorm
poles=[literal_eval(l.removeprefix('ASYMPTOTIC POLE ')) for l in (d/'pole.txt').read_text().splitlines()]
assert poles[-1][0]==5 and (poles[-1][1]*U+u)/256<26
low=25
data={}
for l in (d/'height_bits.txt').read_text().splitlines():
    i,j,b=literal_eval(l.removeprefix('HEIGHT BIT '))
    data[i,j]=((b*L-low)/16384,((b+1)*U+u)/16384)
bounds={}
for i in range(1,6):
    assert 4*data[i,i][1]<15
    for j in range(i,6):
        if i==j:
            bounds[i,j]=data[i,i]
        else:
            lo=(data[i,j][0]-data[i,i][1]-data[j,j][1])/2
            hi=(data[i,j][1]-data[i,i][0]-data[j,j][0])/2
            bounds[i,j]=bounds[j,i]=(lo,hi)
rows=range(1,6)
mid=Matrix([[sum(bounds[i,j])/2 for j in rows]for i in rows])
radius=max(sum((bounds[i,j][1]-bounds[i,j][0])/2 for j in rows)for i in rows)
minor=mid-(Rational(1,50)+radius)*eye(5)
assert all(minor[:i,:i].det()>0 for i in rows)
chg=Matrix([[0,0,-1,0,0],[0,-1,0,0,0],[2,0,-1,-1,0],[1,-1,-1,0,-1],[1,-1,-1,0,0]])
trace=Matrix([[2,-3,-2,1,-1]])*chg.inv()
assert chg.det()==-1 and list(trace)==[-1,-1,-1,1,3]
f=lambda x:x*(x*x-1)*(x*x-4)
small=[(x,y) for x in range(3,100) for y in range(x+1,2*x) if 2*f(y)==3*f(x)]
assert small==[(12,13)]
print(json.dumps(dict(duplication_max_norm=maxnorm,canonical_minus_kummer_upper=u,
    kummer_minus_canonical_upper_used=low,twice_pole_height_lt=26,
    twice_control_heights_lt=15,least_gram_eigenvalue_gt="1/50",
    signed_trace_coordinates=list(map(int,trace)),basis_determinant=-1,small=small),indent=2))
