from itertools import combinations,product
from math import isqrt
p=1000000007
assert all(p%d for d in range(2,isqrt(p)+1))
inv=lambda x:pow(x%p,-1,p)
def det(u,v):return (u[0]*v[1]-u[1]*v[0])%p
def rref(M):
 M=[r[:] for r in M];n=len(M[0]);row=0;piv=[]
 for j in range(n):
  k=next((i for i in range(row,len(M)) if M[i][j]%p),None)
  if k is None:continue
  M[row],M[k]=M[k],M[row];q=inv(M[row][j]);M[row]=[x*q%p for x in M[row]]
  for i in range(len(M)):
   if i!=row:
    q=M[i][j];M[i]=[(a-q*b)%p for a,b in zip(M[i],M[row])]
  piv.append(j);row+=1
 return M,piv

def test(v0,r,A=1,B=20):
 v=v0
 s=(inv(v)-v)*inv(2)%p
 def raw(z):
  u=(v+z*inv(v))%p;w=(1-z)%p
  x=4*u*u*w%p;y=2*u*(u*u-w*w)%p;h=(u*u*w-w**3+s*u*(u*u+w*w))%p
  d=2*u*(u*u+w*w)%p
  assert x and d and (d*d-x*x-y*y)%p==0
  return (x,y,h),d
 zs=[pow(r,A+i,p) for i in range(5)]+[pow(r,B+j,p) for j in range(5)]+[pow(v,4,p)*pow(r,-(A+B+k),p)%p for k in range(2,7)]
 N,D=zip(*map(raw,zs));assert all(det(u,v) for u,v in combinations(N,2))
 cells=[(i,j) for i in range(5) for j in range(5) if 2<=i+j<=6]
 M=[];alphas=[];centers=[]
 for i,j in cells:
  labels=(i,5+j,10+i+j-2);u,v,w=[N[k] for k in labels]
  d=det(u,v);x=(u[2]*v[1]-v[2]*u[1])*inv(d)%p;y=(u[0]*v[2]-v[0]*u[2])*inv(d)%p
  assert (w[0]*x+w[1]*y-w[2])%p==0
  alpha=(det(v,w),det(w,u),d);row=[0]*30
  for k,a in zip(labels,alpha):
   nx,ny,_=N[k];row[2*k]=a;row[2*k+1]=-a*(-ny*x+nx*y)%p
  M.append(row);alphas.append((labels,alpha));centers.append((x,y))
 assert len(set(centers))==19
 T,piv=rref(list(map(list,zip(*M))));assert len(piv)==18
 free=next(i for i in range(19) if i not in piv);lam=[0]*19;lam[free]=1
 for i,k in enumerate(piv):lam[k]=-T[i][free]%p
 assert lam[cells.index((4,2))]!=0
 assert all(sum(lam[i]*M[i][j] for i in range(19))%p==0 for j in range(30))
 f=[0]*15
 for (labels,alpha),(x,y),l in zip(alphas,centers,lam):
  for k,a in zip(labels,alpha):f[k]=(f[k]+l*a*(x*x+y*y)*D[k])%p
 zeros=[(1,)+s for s in product((1,-1),repeat=14) if (f[0]+sum(a*b for a,b in zip(s,f[1:])))%p==0]
 _,cols=rref(M);assert cols==list(range(18));assert not zeros
 print('v',v0,'r',r,'rank',len(piv),'columns',cols,'f',f,'signed words',2**14,'zeros',len(zeros))
 return f,zeros
for v in [1,2,3,4,5]:test(v,2)
