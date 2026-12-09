from fractions import Fraction as F
from itertools import combinations
from math import ceil
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def dist(v):
 i,j=v; return max(abs(i),abs(j),abs(i+j))
V=sorted((i,j) for i in range(-2,3) for j in range(-2,3) if 1<=dist((i,j))<=2)
E=[(x,y) for x,y in combinations(V,2) if (y[0]-x[0],y[1]-x[1]) in D]
I={v:i for i,v in enumerate(V)}
def dotcoeff(v):
 a,b=v;return [F(a)+F(b,2),F(a,2)+F(b)]
def row(x,y):
 z=dotcoeff((y[0]-x[0],y[1]-x[1]));out=[F(0)]*(2*len(V))
 for k in range(2):out[2*I[x]+k]=-z[k];out[2*I[y]+k]=z[k]
 return out
M=[row(x,y) for x,y in E];N=[]
for v in D:
 z=dotcoeff(v);out=[F(0)]*(2*len(V))
 for w in D:
  for k in range(2):out[2*I[w]+k]-=z[k]/6
 for k in range(2):out[2*I[v]+k]+=z[k]
 N.append(out)
def transpose(A):return [list(x) for x in zip(*A)]
def matmul(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in transpose(B)] for a in A]
def rref(A,n):
 A=[row[:] for row in A];r=0;piv=[]
 for j in range(n):
  k=next((k for k in range(r,len(A)) if A[k][j]),None)
  if k is None:continue
  A[r],A[k]=A[k],A[r];v=A[r][j];A[r]=[x/v for x in A[r]]
  for k in range(len(A)):
   if k!=r and A[k][j]:
    v=A[k][j];A[k]=[x-v*y for x,y in zip(A[k],A[r])]
  piv.append(j);r+=1
 return A,piv
A=[a+b for a,b in zip(transpose(M),transpose(N))];R,P=rref(A,len(E));free=[i for i in range(len(E)) if i not in P]
assert all(not any(r) for r in R[len(P):])
K=[]
for j in free:
 z=[F(0)]*len(E);z[j]=F(1)
 for i,p in enumerate(P):z[p]=-R[i][j]
 K.append(z)
B=[]
for k in range(6):
 a=[F(0)]*len(E)
 for i,p in enumerate(P):a[p]=R[i][len(E)+k]
 # Remove nullspace component, obtaining minimum norm rational coefficient vector.
 if K:
  H=matmul(K,transpose(K));rhs=matmul(K,[[x] for x in a]);T,piv=rref([x+y for x,y in zip(H,rhs)],len(K));assert len(piv)==len(K)
  a=[x-sum(K[j][i]*T[j][-1] for j in range(len(K))) for i,x in enumerate(a)]
 B.append(a)
assert matmul(B,M)==N
C=sum(x*x for row in B for x in row)
print('vertices',len(V),'edges',len(E),'rank',len(P),'nullity',len(K))
print('C Frobenius squared',C,'=',float(C),'integer upper',ceil(C))
print('epsilon threshold',F(1,16*(1+ceil(C))))
print('edge order',E)
print('first row',list(map(str,B[0])))
print('all rows squared norm', [str(sum(x*x for x in row)) for row in B])
