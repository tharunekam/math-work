from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
from math import isqrt
import json
def balanced(t,amp_weights):
 pos=list(combinations(range(t),t//2));return[([amp if j in S else -amp for j in range(t)],wt/len(pos)) for amp,wt in amp_weights if wt for S in pos]
def small(t,var,step):
 q=isqrt(var.numerator//(var.denominator*step*step));lo=step*q;hi=lo+step;theta=(var-lo*lo)/(hi*hi-lo*lo)
 return balanced(t,[(lo,1-theta),(hi,theta)])
def E(law,f):return sum(w*f(v) for v,w in law)
out=[]
for t,B,r in [(4,128,16),(4,256,16),(6,128,16),(4,256,32)]:
 m=B//2;p=F(r,B);a=p*(1-p)/(B-1);sig=F(r,8)*(1-p);nu=(B*B*p*(1-p)-sig)/(4*(B-1))
 Z=small(t,sig,2);Y=small(t,nu,1);AZ=r//4;AY=r//8
 ZH=balanced(t,[(0,1-sig/(AZ*AZ)),(AZ,sig/(AZ*AZ))]);YH=balanced(t,[(0,1-nu/(AY*AY)),(AY,nu/(AY*AY))])
 assert all(w>=0 for law in [Z,Y,ZH,YH] for _,w in law)
 checks=0
 for L,H in [(Z,ZH),(Y,YH)]:
  for deg in range(4):
   for I in combinations_with_replacement(range(t),deg):
    f=lambda v,I=I:__import__("math").prod(v[i] for i in I)
    assert E(L,f)==E(H,f);checks+=1
 alpha=F(7,8)*a;beta0=sig/((t-1)*B*B);betas=4*nu/((t-1)*B*B)
 mean=lambda f:sum(wz*wy*f(z,y) for z,wz in Z for y,wy in Y)
 C=lambda z,y,j,s:F(r+z[j],2)+s*y[j]
 assert all(0<=C(z,y,j,s)<=m for z,_ in Z for y,_ in Y for j in range(t) for s in [-1,1])
 same=mean(lambda z,y:C(z,y,0,1)*(C(z,y,0,1)-1)/(m*(m-1)))
 opp=mean(lambda z,y:C(z,y,0,1)*C(z,y,0,-1)/(m*m))
 assert same==opp==p*p-alpha
 for s0,s1 in product([-1,1],repeat=2):
  cross=mean(lambda z,y:C(z,y,0,s0)*C(z,y,1,s1)/(m*m))
  assert cross==p*p-beta0-betas*s0*s1
 lam=p*(1-p)+alpha
 assert lam-(alpha-beta0)*B==beta0*t*B
 assert lam==betas*(t-1)*B
 out.append(dict(t=t,B=B,r=r,sigma2=str(sig),nu=str(nu),mixed_vector_moments_through3=checks,pair_identities="passed",global_kernel_equalities="passed",fourth_Z_gain=str(E(ZH,lambda z:z[0]**4)-E(Z,lambda z:z[0]**4)),fourth_Y_gain=str(E(YH,lambda y:y[0]**4)-E(Y,lambda y:y[0]**4))))
print(json.dumps(dict(scope="Exact finite diagnostics of the variable-total globally parity-balanced pair law and its tail-matched first three moments; not a full quartic PSD construction.",cases=out),indent=2))
