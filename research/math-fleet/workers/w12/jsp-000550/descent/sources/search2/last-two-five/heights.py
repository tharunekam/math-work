"""Recover rational height intervals, a coefficient eigenbound and the arithmetic Gaudron data."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import factorial
from ast import literal_eval
import json
import sympy as s
here=Path(__file__).resolve().parent
def exp_lower(z):return sum(F(z)**k/factorial(k)for k in range(100))
def calc(case):
   p=here/f'r{case}'
   h=json.loads((p/'duplication.json').read_text())
   up=next(k for k in range(1,100)if exp_lower(3*k)>max(h["one_norms"]))
   low=json.loads((p/'projective.json').read_text())['height_difference_lower_error_bound']
   pole=literal_eval((p/'pole.txt').read_text().splitlines()[-1].removeprefix("ASYMPTOTIC POLE "))
   assert pole[0]==5
   pole_doubled=(pole[1]*F(7,10)+up)/256
   N=22
   L=2*sum(F(1,(2*i+1)*3**(2*i+1))for i in range(N))
   U=L+F(9,4*(2*N+1)*3**(2*N+1))
   he={}
   for row in (p/'height_bits.txt').read_text().splitlines():
       i,j,b=literal_eval(row.removeprefix("HEIGHT BIT "));he[i,j]=((b*L-low)/16384,((b+1)*U+up)/16384)
   rank=4 if case==43 else max(k for k,_ in he);he={k:v for k,v in he.items()if max(k)<=rank};M={}
   for (i,j),v in he.items():
       M[i,j]=M[j,i]=v if i==j else ((v[0]-he[i,i][1]-he[j,j][1])/2,(v[1]-he[i,i][0]-he[j,j][0])/2)
   mid=s.Matrix(rank,rank,lambda i,j:sum(M[i+1,j+1])/2)
   error=max(sum((M[i,j][1]-M[i,j][0])/2 for j in range(1,rank+1))for i in range(1,rank+1))
   for inv in (10,20,50,100,500,10000,10**6):
       B=mid-(s.Rational(1,inv)+error)*s.eye(rank)
       if all(B[:j,:j].det()>0 for j in range(1,rank+1)):break
   else:raise AssertionError('no usable Gram lower bound')
   J=max(sum(q[i-1]*q[j-1]*M[i,j][int(q[i-1]*q[j-1]>0)]/4 for i in range(1,rank+1)for j in range(1,rank+1))for q in product((-1,1),repeat=rank))
   ceil=lambda k:-(-k.numerator//k.denominator)
   return {"rank_of_displayed_subgroup":rank,"quotient_height_errors":[low,up],"lambda_min_gt":str(F(1,inv)),
          "twice_controls_height_lt":ceil(4*max(he[i,i][1]for i in range(1,rank+1))),
          "twice_pole_height_lt":ceil(pole_doubled),"rounding_cube_height_lt":ceil(J)}
if __name__=='__main__':print(json.dumps({k:calc(k)for k in (3,43)},indent=2))
