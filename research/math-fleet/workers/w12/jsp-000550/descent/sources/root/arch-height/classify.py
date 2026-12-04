"""Exhaust the coefficient-two equation below its archimedean cutoff.
The only approximation to 2^(1/5) used here is an integer bracket certified
by fifth powers; every enumeration box and every final root is integral.
"""
from math import gcd,isqrt
from fractions import Fraction as Q
from pathlib import Path
import hashlib,json
def F(t):return t*(t*t-1)*(t*t-4)
def floor5(n):
 l,r=0,1<<(1+(n.bit_length()+4)//5)
 while r-l>1:
  k=(r+l)//2
  if k**5<=n:l=k
  else:r=k
 return l
def ceil(p,q):return -((-p)//q)
S=1<<400
L=floor5(2*S**5)
assert L**5<2*S**5<(L+1)**5
def convergents(l,s):
 a,b=0,1;c,d=1,0; seq=[]
 while s:
  t,v=divmod(l,s);p,q=a+t*c,b+t*d
  seq.append((p,q));a,b,c,d=c,d,p,q;l,s=s,v
 return seq
cf=convergents(L,S);limit=10**47;shifts=[];dirs=set();tested=0
k=1
while k<=limit:
 i=max(j for j,(_,q) in enumerate(cf) if q<=k)
 u,v=cf[i],cf[i+1];p0,q0=u;p1,q1=v
 assert abs(p0*q1-p1*q0)==1
 # For k<=q<2k the residual r=p−qL/S has |r|<7/k+2k/S<8/k.
 assert 2*k*k<S
 def coefficient_cap(t):
  p,q=t;return (8*q*S+2*k*k*abs(p*S-q*L))//(k*S)
 capA,capB=coefficient_cap(v),coefficient_cap(u)
 near=0
 for a in range(-capA,capA+1):
  for b in range(-capB,capB+1):
   p,q=a*p0+b*p1,a*q0+b*q1
   if k<=q<2*k and q<=limit and q<p<2*q and gcd(p,q)==1 and abs(p*S-q*L)*k<8*S:
    assert (p,q) not in dirs
    dirs.add((p,q));near+=1
 tested+=(2*capA+1)*(2*capB+1)
 shifts.append([k,capA,capB,near]);k*=2
def scale_solutions(p,q):
 A=p**5-2*q**5;B=-5*(p**3-2*q**3);C=4*(p-2*q)
 assert A!=0
 dsc=B*B-4*A*C
 if dsc<0:return []
 v=isqrt(dsc)
 if v*v!=dsc:return []
 ans=set()
 for sign in [-1,1]:
  u,r=divmod(-B+sign*v,2*A)
  if r or u<=0:continue
  d=isqrt(u)
  if d*d==u and d*q>=3 and d*q<=limit:
   assert F(d*p)==2*F(d*q);ans.add((d*q,d*p))
 return sorted(ans)
small={(x,y) for x in range(3,100) for y in range(x+1,2*x) if F(y)==2*F(x)}
large={z for pq in dirs for z in scale_solutions(*pq) if z[0]>=100}
assert small=={(7,8)} and not large
def dig(v):return hashlib.sha256(json.dumps(v,separators=(',',':')).encode()).hexdigest()
print(json.dumps(dict(center_cap=limit,root_denominator_exponent=400,root_bracket_numerator=str(L),
 dyadic_blocks=len(shifts),dyadic_record_sha256=dig(shifts),lattice_pairs_checked=tested,
 primitive_directions_retained=len(dirs),primitive_direction_list_sha256=dig(sorted(dirs)),
 positive_center_solutions_x_at_least_three=sorted(small|large),
 positive_binomial_solutions_N_ge_5=[[x+2,y+2] for x,y in sorted(small|large)],
 original_all_length_claim=False),indent=2))
