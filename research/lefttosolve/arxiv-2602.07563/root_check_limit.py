"""Independent limiting-constant enclosure: interval Horner on real subintervals.
No Bernstein conversion. Coefficients below order 15 are also calculated
exactly via backward recursion with arbitrary rational integers.
"""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from hashlib import sha256
import json
N=132; B=2**192
@cache
def exact(s,d,r):
 if r==0:return F(d==0)
 if d==0 or d>r:return F(0)
 return (exact(s,d,r-1)-exact(s+1,d,r-1)-exact(s,d-1,r-1))/(s*d)
def build():
 low={(s,0):B for s in range(1,N+3)};high=dict(low);sums=[(B,B)]
 for r in range(1,N+1):
  ln={};hn={}
  for s in range(N+1-r,0,-1):
   for d in range(r,0,-1):
    den=s*d
    ln[s,d]=(low.get((s,d),0)-high.get((s+1,d),0)-high.get((s,d-1),0))//den
    hn[s,d]=-((-high.get((s,d),0)+low.get((s+1,d),0)+low.get((s,d-1),0))//den)
  low,high=ln,hn
  sums.append((sum(low[1,d] for d in range(1,r+1)),sum(high[1,d] for d in range(1,r+1))))
 c=[(F(1),F(1))]+[(F(a[0]-b[1],B),F(a[1]-b[0],B)) for a,b in zip(sums[1:],sums)]
 for r in range(1,15):
  h=sum(exact(1,d,r) for d in range(r+1))-sum(exact(1,d,r-1) for d in range(r))
  assert c[r][0]<=h<=c[r][1]
 return c
def horner(poly,l,r):
 a=b=F(0)
 for x,y in reversed(poly):
  a,b=x+min(a*l,a*r,b*l,b*r), y+max(a*l,a*r,b*l,b*r)
 return a,b
def cap(x):
 t=x*F(5,6)
 return 5832*t**(N+1)/(1-t)
c=build();der=[(j*a,j*b) for j,(a,b) in enumerate(c) if j]
u=F(5,6);tail=5832*u**(N+1)*((N+1)/(1-u)+u/(1-u)**2)
upper=max(horner(der,F(j,64),F(j+1,64))[1] for j in range(64))+tail
assert upper<-F(39,100)
complex_tail=sum(j*max(abs(a),abs(b)) for j,(a,b) in enumerate(c) if j>=4)+tail
assert complex_tail < F(1,16)
assert [sum(exact(1,d,r) for d in range(r+1))-(sum(exact(1,d,r-1) for d in range(r)) if r else 0) for r in range(4)]==[1,-2,1,-F(7,48)]
l=F('0.7563352623196108600');r=F('0.7563352623196108602')
lo=horner(c,l,l)[0]-cap(l);hi=horner(c,r,r)[1]+cap(r)
assert lo>0>hi
out={'method':'independent outward dyadic recurrence + interval Horner on 64 rational subintervals; order 1..14 also checked as exact Fractions backward memoization',
     'degree':N,'complex_derivative_tail_less_than':'1/16','all_unit_disk_real_part_derivative_less_than':'-3/8','precision_bits':192,'analytic_uniform_bound_input':5832,'Cauchy_radius':'6/5','exact_signs':{'left':1,'right':-1},
     'monotonicity_upper_less_than':'-39/100','isolating_interval':[str(l),str(r)],
     'decimal_interval':['0.7563352623196108600','0.7563352623196108602'],
     'inference':'conditional on stated common analytic disk/rational limiting recurrence; ordinary verification not a Lean checker'}
Path(__file__).with_name('ROOT_LIMIT_NUMERIC.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
