"""Independent interval proof by ordinary convolution. No Kronecker digits,
no derivative error transfer, no packed modulus or product code imported."""
import json
from math import comb
from fractions import Fraction as F
from pathlib import Path
import rank6_coefficients as raw
def ceil(a,b):return -((-a)//b)
def main():
 d=15;B=1<<192
 res=json.loads(Path(__file__).with_name('RANK6_SHARP_COEFFICIENTS.json').read_text())
 p=res['radius_polynomial_ascending'];assert p==raw.square()
 x=F(res['transport_left']);y=F(res['transport_right'])
 X=x.numerator*B//x.denominator;Y=ceil(y.numerator*B,y.denominator)
 def ev(p,u):
  v=F(0)
  for a in p[::-1]:v=v*u+a
  return v
 assert ev(p,F(X,B))>0>ev(p,F(Y,B))
 entries=raw.offset();V=[]
 for s in range(d+1):
  co=[]
  for a in range(d+1):
   for b in range(d+1):
    lo=hi=0
    for k in range(d,-1,-1):
     # coefficient of s^s in (s-1)^k(s+1)^(d-k)
     tr=sum(comb(k,j)*comb(d-k,s-j)*(-1)**(k-j) for j in range(k+1) if 0<=s-j<=d-k)
     v=entries[a,b][k]*tr*B
     lo=(lo*(Y if lo<0 else X))//B+v
     hi=ceil(hi*(X if hi<0 else Y),B)+v
    co.append((a,b,lo,hi))
  V.append(co)
 assert all(l>0 for a,b,l,h in V[d] if a or b)
 w=2*d+1;mins=[]
 for j in range(d):
  vals=[0]*(w*w)
  for s in range(max(0,2*j-d),j+1):
   r=2*j-s;sgn=(-1)**(s+j);mult=1 if s==r else 2
   for a,b,L,H in V[s]:
    for i,f,l,h in V[r]:
     t=(L*l,L*h,H*l,H*h)
     vals[(a+i)*w+b+f]+=(min(t) if sgn==1 else -max(t))*mult
  assert min(vals)>0
  mins.append(str(min(vals)));print('independent positive coefficients',j,flush=True)
 out={'independent_route':'interval Horner on a dyadic radius box; plain signed convolution without coefficient packing',
    'lower_radius':str(F(X,B)),'upper_radius':str(F(Y,B)),'precision_bits':192,
    'positive_arc_coefficients':d*w*w,'positive_endpoint_coefficients':255,
    'minimum_per_C_j_in_units_of_2^-384':mins}
 Path(__file__).with_name('RANK6_INDEPENDENT_CIRCLE.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
