from fractions import Fraction as F
from math import isqrt
import json
def center(M):
 t=len(M);row=[sum(r)/t for r in M];col=[sum(M[i][j] for i in range(t))/t for j in range(t)];g=sum(row)/t
 return [[M[i][j]-row[i]-col[j]+g for j in range(t)] for i in range(t)]
def norm2(M):return sum(x*x for r in M for x in r)
def bil(x,M,y):return sum(x[i]*M[i][j]*y[j] for i in range(len(x)) for j in range(len(y)))
def law(t,amp):
 st=[([0]*t,F(1,2))]
 for i in range(t):
  for j in range(t):
   if i==j:continue
   z=[0]*t;z[i]=amp;z[j]=-amp;st.append((z,F(1,2*t*(t-1))))
 return st
out=[]
for t in [4,6]:
 A=center([[F((3*i+5*j)%11+(3*j+5*i)%11-10) for j in range(t)] for i in range(t)])
 D=center([[F((7*i+2*j)%13+(7*j+2*i)%13-12) for j in range(t)] for i in range(t)])
 B=center([[F((5*i+7*j)%17-8) for j in range(t)] for i in range(t)])
 P=[[F(int(i==j))-F(1,t) for j in range(t)] for i in range(t)]
 rho=F(1,5);uZ=F(4);uY=F(9);sig=rho*uZ/t;nu=rho*uY/t
 for name,AA,BB,DD in [("general",A,B,D),("trace_contrast",P,[[F(0)]*t for _ in range(t)],[[ -uZ/uY*x for x in row] for row in P])]:
  lhs=sum((AA[i][i]+AA[j][j]-2*AA[i][j])**2 for i in range(t) for j in range(i+1,t))
  rhs=2*norm2(AA)+t*sum(AA[i][i]**2 for i in range(t))+sum(AA[i][i] for i in range(t))**2
  assert lhs==rhs
  Z=law(t,2);Y=law(t,3);E1=E2=F(0)
  for z,wz in Z:
   for y,wy in Y:
    val=bil(z,AA,z)+2*bil(z,BB,y)+bil(y,DD,y)
    E1+=wz*wy*val;E2+=wz*wy*val*val
  var=rho*E2-rho*rho*E1*E1
  bound=2/rho*(sig*sig*norm2(AA)+2*sig*nu*norm2(BB)+nu*nu*norm2(DD))
  assert var>=bound
  out.append(dict(t=t,case=name,conditional_joint_states=len(Z)*len(Y),root_frame="exact identity passed",variance=str(var),lower_bound=str(bound),ratio=str(var/bound)))
params=[];K=2**20;rho=F(64,K)
for t in [64,68,128,1024]:
 r=K*t;B=t*r*(2*r-1)//2;p=F(r,B);sig=F(r,8)*(1-p);nu=(B*B*p*(1-p)-sig)/(4*(B-1))
 uz=t*sig/rho;uy=t*nu/rho
 AZ=2*isqrt(uz.numerator//(4*uz.denominator))+2;AY=isqrt(uy.numerator//uy.denominator)+1
 assert F(AZ,2)+AY+1<=F(r,8)
 assert rho*uz/t==sig and rho*uy/t==nu
 params.append(dict(t=t,r=r,max_Z_amplitude=AZ,max_Y_amplitude=AY,after_conditioning_count_support="at least3r/8 and at most5r/8",exact_variances="passed"))
print(json.dumps(dict(scope="Exact checks of the activated-transfer quadratic frame and its valid integer amplitude ranges. No comparison with the Sidon collision operator is claimed.",quadratic_frames=out,model_parameters=params),indent=2))
