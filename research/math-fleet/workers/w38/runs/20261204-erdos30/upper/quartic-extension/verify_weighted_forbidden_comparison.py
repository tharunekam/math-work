from fractions import Fraction as F
from itertools import combinations
import sympy as s
import json,random
m,p,v,H=s.symbols('m p v H')
b=p*m*(1-p);a=1-2*p
D2=m*(m-1);D3=D2*(m-2);D4=D3*(m-3)
x,y,z=s.symbols('x y z')
fall=lambda R,k:s.prod(R-j for j in range(k))
A=lambda d,R:sum(s.binomial(d,k)*(-p)**(d-k)*fall(R,k)/fall(m,k) for k in range(d+1))
def expectation(expr,vars,covs):
 poly=s.Poly(s.cancel(expr),*vars)
 out=0
 for powers,c in poly.terms():
  deg=sum(powers)
  if deg==0:out+=c
  elif deg==2:
   inds=[i for i,j in enumerate(powers) for _ in range(j)]
   out+=c*covs[tuple(inds)]
  elif deg==4:out+=c*H
  elif deg in [1,3]:pass
  else:raise AssertionError(deg)
 return s.factor(out)
g,h,j=s.symbols('g h j')
# Four sites in one population.
M4=expectation(s.expand(A(4,p*m+x)*D4),[x],{(0,0):v})/D4
Caa=(v-b)/D2
correction=6*(2*m-3)*v*v/(m*(m-1))+(11-(60*m-72)*p*(1-p)/(m-1))*v-6*b*(1-(5*m-6)*p*(1-p)/(m-1))
assert s.factor(M4-3*Caa*Caa-((H-3*v*v)+correction)/D4)==0
# Three in A, one in B.
den=D3*m
M31=expectation(s.expand(A(3,p*m+x)*(y/m)*den),[x,y],{(0,0):v,(0,1):g,(1,1):v})/den
expected=((H-3*v*g)+(2-6*p*(1-p)+6*(v-b)/m)*g)/den
assert s.factor(M31-3*Caa*g/m**2-expected)==0
# Two each in A,B.
den=D2**2
M22=expectation(s.expand(A(2,p*m+x)*A(2,p*m+y)*den),[x,y],{(0,0):v,(0,1):g,(1,1):v})/den
expected=(H-v*v-2*g*g)/den+2*g*g*(1/den-1/m**4)+a*a*g/den
assert s.factor(M22-Caa*Caa-2*g*g/m**4-expected)==0
# Two in A, one each in B,C.
den=D2*m*m
M211=expectation(s.expand(A(2,p*m+x)*(y/m)*(z/m)*den),[x,y,z],{(0,0):v,(0,1):g,(0,2):h,(1,1):v,(1,2):j,(2,2):v})/den
expected=(H-v*j-2*g*h)/den+2*g*h/(m**4*(m-1))
assert s.factor(M211-Caa*j/m**2-2*g*h/m**4-expected)==0
# Four different populations is directly the count cumulant divided by m^4.

def isap(T):
 aa,bb,cc=sorted(T);return aa+cc==2*bb
rng=random.Random(303030)
ap_cases=[]
for n in [7,8,10,12]:
 pairs=list(combinations(range(n),2))
 raw={e:F(rng.randrange(-4,5)) for e in pairs}
 deg=[sum(v for e,v in raw.items() if i in e) for i in range(n)]
 u=[(deg[i]-sum(deg)/F(2*(n-1)))/F(n-2) for i in range(n)]
 f={e:raw[e]-u[e[0]]-u[e[1]] for e in pairs}
 assert all(sum(value for e,value in f.items() if i in e)==0 for i in range(n))
 C=[[F(4) if i==j else F(rng.randrange(-2,3)) for j in range(n)] for i in range(n)]
 for i in range(n):
  for j in range(i):C[i][j]=C[j][i]
 ff=lambda i,j:F(0) if i==j else f[tuple(sorted((i,j)))]
 FC=[[sum(ff(i,k)*C[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
 lhs=F(0)
 for Q in combinations(range(n),4):
  mult=sum(isap(T) for T in combinations(Q,3))
  aa,bb,cc,dd=Q
  for e,gp in [((aa,bb),(cc,dd)),((aa,cc),(bb,dd)),((aa,dd),(bb,cc))]:
   cross=sum(C[i][j] for i in e for j in gp)
   lhs+=2*mult*f[e]*f[gp]*cross
 main=F(0);local=F(0)
 for T in combinations(range(n),3):
  if not isap(T):continue
  aa,bb,cc=T
  for center in T:
   ends=[i for i in T if i!=center]
   main+=2*f[tuple(ends)]*(FC[center][ends[0]]+FC[center][ends[1]])
  weight=C[0][0]+C[aa][bb]+C[aa][cc]+C[bb][cc]
  local-=4*weight*(f[aa,bb]*f[aa,cc]+f[aa,bb]*f[bb,cc]+f[aa,cc]*f[bb,cc])
 assert lhs==main+local
 ap_cases.append(dict(n=n,weighted_AP_cross_identity="exact",quadratic_value=str(lhs)))

K=2**20;t=2**46;r=K*t;B=t*r*(2*r-1)//2;p0=F(r,B);rho=F(1,64);sq=2**23
scaled=F(1,16)-F(4*r,B)-(86424*sq+332304)*p0*r-884896*p0*p0*r-F(4032,r)-F(168,rho*K)
assert scaled>F(1,32)
assert F(65,128)+F(3,16)<=1
result=dict(scope="Exact cumulant and weighted-AP algebra plus the weighted forbidden-moment error budget. The averaged mixed/arithmetic complement remains unproved; no quartic PSD or Erdos30 result is claimed.",population_multiplicity_identities=["4","3+1","2+2","2+1+1","1+1+1+1"],identities="all exact symbolic identities passed",weighted_AP_checks=ap_cases,parameters=dict(K=K,t=str(t),rho=str(rho),scaled_diagonal_margin=str(scaled),certified_margin="greater than p^2/(32r), including the prior cubic/quartic repair error"),cumulant_bound="|kappa4_global| <= [12/(rho*K*r)+24/r^2]p^4")
print(json.dumps(result,indent=2))
