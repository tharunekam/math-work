"""Classify low multiples and their 2-torsion translates on the primitive Vieta arm (1,k+4,(k+3)^2)."""
from fractions import Fraction
from math import gcd,lcm,isqrt,prod
from pathlib import Path
import json
from sympy import QQ, Poly, Symbol, Rational, ceiling
from sympy.polys.fields import field
E,k=field("k",QQ)
a,b,c=E.one,k+4,(k+3)**2
A=a+b+c;B=a*b+b*c+c*a;C=a*b*c
base=(0*k,1+0*k)
def add(P,Q):
 if P is None:return Q
 if Q is None:return P
 x,y=P;u,v=Q
 if x==u:
  if y==-v:return None
  s=(3*C*x*x+2*B*x+A)/(2*y)
 else:s=(v-y)/(u-x)
 z=(s*s-B)/C-x-u
 return z,s*(x-z)-y

def classify(f):
 X=Symbol('k');P=Poly(f.numer.as_expr(),X,domain=QQ);Q=Poly(f.denom.as_expr(),X,domain=QQ)
 quot,rem=P.div(Q);D,IQ=quot.clear_denoms()
 if not rem:return {'polynomial':str(quot.as_expr())}
 # No integer f(k) above the last nonnegative root of Q, D*rem, Q±D*rem.
 R=D*rem; cut=1
 for poly in [Q,R,Q+R,Q-R]:
  if poly.is_zero:continue
  for ((lo,hi),_) in poly.intervals(inf=0,eps=1):cut=max(cut,int(ceiling(hi)))
 # An alternate support by the denominating resultant: Q(k) divides
 # res(P,Q) for integer polynomials. Direct finite enumeration suffices here.
 if cut>500000: return {'cut':cut,'defer':True,'degrees':[P.degree(),Q.degree()]}
 ip=tuple(int(v) for v in (P*P.clear_denoms()[0]).all_coeffs());iq=tuple(int(v) for v in (Q*Q.clear_denoms()[0]).all_coeffs())
 pd=int(P.clear_denoms()[0]);qd=int(Q.clear_denoms()[0])
 def horner(c,k):
  x=0
  for a in c:x=x*k+a
  return x
 hits=[]
 for t in range(1,cut+1):
  den=horner(iq,t)*pd;num=horner(ip,t)*qd
  if den and num%den==0 and num//den>0:
   z=num//den;Y2=(z+1)*((t+4)*z+1)*((t+3)**2*z+1)
   assert isqrt(Y2)**2==Y2;hits.append((t,z))
 return {'cut':cut,'degrees':[P.degree(),Q.degree()],'hits':hits}

def main(nmax=8):
 P=None;out=[]
 # The other two torsion translates of a positive-component real point cannot
 # have positive abscissa. Include all three for sign and specialization checks.
 for n in range(1,nmax+1):
  P=add(P,base)
  for i,r in enumerate([None,-1/a,-1/b,-1/c]):
   pt=add(P,(r,0*k)) if r is not None else P
   if pt is None:continue
   ch=classify(pt[0]);ch.update(n=n,torsion=i);out.append(ch);print(ch,flush=True)
 Path(__file__).with_name('vieta-sections-result.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__': main()
