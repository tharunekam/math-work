from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json
out=[]
for t,B,r in [(4,8,4),(4,12,4),(4,16,8),(6,12,6)]:
 n=t*B;m=B//2;p=F(r,B);a=p*(1-p)/(B-1);nu=F(B*B,4)*a
 q=isqrt(nu.numerator//nu.denominator)
 theta=(nu-q*q)/(2*q+1)
 states=[]
 for amp,wt in [(q,1-theta),(q+1,theta)]:
  if wt==0:continue
  pos=list(combinations(range(t),t//2))
  for S in pos:states.append(([amp if j in S else -amp for j in range(t)],wt/len(pos)))
 EY=lambda f:sum(w*f(y) for y,w in states)
 assert sum(w for y,w in states)==1
 assert all(sum(y)==0 and all(0<=r//2+v<=m and 0<=r//2-v<=m for v in y) for y,w in states)
 assert EY(lambda y:y[0])==0 and EY(lambda y:y[0]**2)==nu
 assert EY(lambda y:y[0]*y[1])==-nu/(t-1)
 ss=EY(lambda y:F((r//2+y[0])*(r//2+y[0]-1),m*(m-1)))
 so=EY(lambda y:F((r//2+y[0])*(r//2-y[0]),m*m))
 assert ss==so==p*p-a
 for s0 in [-1,1]:
  for s1 in [-1,1]:
   cross=EY(lambda y:F((r//2+s0*y[0])*(r//2+s1*y[1]),m*m))
   assert cross==p*p-s0*s1*a/(t-1)
 out.append(dict(t=t,B=B,r=r,states=len(states),nu=str(nu),amplitudes=[q,q+1],mix=str(theta),all_moment_identities="passed"))
mixed=[]
for N in [4,5,8,12]:
 edges=list(combinations(range(N),2))
 u={(a,b,z):F((7*a+3*b+11*z)%17-8,13) for a,b in edges for z in range(N)}
 beta={(a,b):sum(u[a,b,z] for z in range(N)) for a,b in edges}
 gamma={(a,z):sum(u[min(a,b),max(a,b),z] for b in range(N) if b!=a) for a in range(N) for z in range(N)}
 s={a:sum(beta[min(a,b),max(a,b)] for b in range(N) if b!=a) for a in range(N)}
 delta={(a,z):gamma[a,z]-s[a]/N for a in range(N) for z in range(N)}
 D={z:sum(delta[a,z] for a in range(N)) for z in range(N)}
 Ru={(a,b,z):beta[a,b]/N+(delta[a,z]+delta[b,z])/(N-2)-D[z]/((N-1)*(N-2)) for a,b in edges for z in range(N)}
 assert all(sum(Ru[a,b,z] for z in range(N))==beta[a,b] for a,b in edges)
 assert all(sum(Ru[min(a,b),max(a,b),z] for b in range(N) if b!=a)==gamma[a,z] for a in range(N) for z in range(N))
 mixed.append(dict(N=N,triple_count=len(u),right_inverse="all exact pair margins passed"))
print(json.dumps(dict(scope="Exact rational diagnostics for the candidate globally parity-balanced baseline and mixed-color cubic marginal inverse; not a completed quartic extension.",balanced_block_laws=out,mixed_color_inverses=mixed),indent=2))
