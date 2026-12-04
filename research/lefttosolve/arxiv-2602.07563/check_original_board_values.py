"""Independent backward Markov recursion compared with exact P(u)/D(u);
then real-root bracketing directly on integer polynomials, including k=20.
"""
from check_square_origin_counts import poly,primitive
from check_extended_square_counts import shifted
from fractions import Fraction as F
from functools import cache
from math import prod
from pathlib import Path
import json
def evaluate(p,u):
 b,c=u.numerator,u.denominator
 y=p[-1];d=c
 for a in reversed(p[:-1]):
  y=b*y+d*a;d*=c
 return y
def at(p,u):
 res=0
 for a in p[::-1]:res=a+res*u
 return res
def queue(k,u):
 @cache
 def f(i,d):
  if i==k:return (1-u)**-d
  v=(k-i)*f(i+1,d+1)
  if d:v+=d*f(i,d-1)
  return v/(k-i+d-F(k*d,i)*u)
 return f(1,1)
def main():
 rows=[]
 for k in range(3,21):
  p=poly(k);T=[F(-4,3),F(-7,9),F(1,8),F(2,3),F(9,10)]
  for u in T:
   D=prod(1-F(k*(i-j),i*(k-j))*u for i in range(1,k+1) for j in range(i))
   assert at(p,u)==D*queue(k,u)
  scaled=shifted(primitive(p),1,F(1,k*(k-2)))
  lo=F(0);hi=F(1);s=evaluate(scaled,lo);t=evaluate(scaled,hi)
  assert (s>0)!=(t>0) and s*t
  for _ in range(68):
   mp=(lo+hi)/2;c=evaluate(scaled,mp)
   assert c
   if (s>0)==(c>0):lo=mp
   else:hi=mp
  shift=lambda x:k+x/(k-2)
  rows.append({'k':k,'independent_markov_values_checked':list(map(str,T)),
   'scaled_t_rational_bracket':[str(lo),str(hi)],'physical_z_rational_bracket':[str(shift(lo)),str(shift(hi))]})
  print(k,float(shift(lo)),float(lo),flush=True)
 Path(__file__).with_name('INDEPENDENT_BOARD_VALUES.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':main()
