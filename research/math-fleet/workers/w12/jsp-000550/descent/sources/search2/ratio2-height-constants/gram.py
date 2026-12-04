"""Enclose the genus-two canonical height pairing by rational intervals."""
from ast import literal_eval
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json
from sympy import Matrix, eye, Rational
HERE=Path(__file__).resolve().parent
# atanh(1/3) gives log(2) with a geometric positive upper tail
N=24
L=2*sum((F(1,(2*i+1)*3**(2*i+1)) for i in range(N)),F())
U=L+F(9,4*(2*N+1)*3**(2*N+1))
h={}
for line in (HERE/'height_bits.txt').read_text().splitlines():
 i,j,b=literal_eval(line.removeprefix('HEIGHT BIT '))
 h[i-1,j-1]=((b*L-9)/4096,((b+1)*U+7)/4096)
lo=[[F()]*4 for _ in range(4)]
hi=[[F()]*4 for _ in range(4)]
for i in range(4):
 for j in range(i,4):
  if i==j:
   l,u=h[i,j]
  else:
   l=(h[i,j][0]-h[i,i][1]-h[j,j][1])/2
   u=(h[i,j][1]-h[i,i][0]-h[j,j][0])/2
  lo[i][j]=lo[j][i]=l
  hi[i][j]=hi[j][i]=u
M=Matrix([[(lo[i][j]+hi[i][j])/2 for j in range(4)]for i in range(4)])
e=max(sum((hi[i][j]-lo[i][j])/2 for j in range(4)) for i in range(4))
B=M-(Rational(1,20)+e)*eye(4)
assert all(B[:j,:j].det()>0 for j in range(1,5))
def sqrt_upper(q):
 d=100000
 return F(isqrt(q.numerator*d*d//q.denominator)+1,d)
rounding=sum(sqrt_upper(h[i,i][1]) for i in range(4))**2/4
assert rounding<F(20,3)
# exp(U+9)<exp(47/3)< 6400000 via log(2), or a fully rational Taylor upper bound
a=F(47,3)
from math import factorial
taylor=sum(a**k/factorial(k) for k in range(100))
tail=a**100/factorial(100)/(1-a/101)
assert taylor+tail<6400000
change=Matrix([[1,1,0,-1],[0,0,1,0],[0,1,1,-1],[1,2,1,-1]])
assert abs(change.det())==1
print(json.dumps(dict(height_error_global_one_sided=[9,7],height_lower_eigenvalue='1/20',
                      binary_scaling_multiplier=64,rounded_coset_height_upper='20/3',alternate_index_upper=2*(2*6400000+1)**4,
                      actual_basis_change_det=int(change.det()),actual_index=1,
                      coefficient_upper_squared='20*(3*log(x)+log(600)+7)'),indent=2))
