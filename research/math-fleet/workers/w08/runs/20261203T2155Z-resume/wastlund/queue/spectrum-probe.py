import numpy as np,math
def build(k,m,n):
 V=[(i,j) for i in range(k+1) for j in range(i+1)]
 z=len(V); C=np.zeros(z);C[0]=1.;A=np.zeros((z,z))
 for u,(i,j) in enumerate(V[1:],1):
  h=n-k+i
  if j<i:
   p=V.index((i-1,j));C[u]+=C[p]/(m-j);A[u]+=A[p]/(m-j)
  if j:
   p=V.index((i-1,j-1));C[u]+=C[p];A[u]+=A[p]
   A[u,V.index((i,j-1))]+=(i-j+1)/h
  A[u,u]+=(i-j)/((m-j)*h) if i>j else 0
 A=A*C.reshape(1,-1)/C.reshape(-1,1); A*=m*n/k
 B=A[:-1,:-1]-A[-1:,:-1]
 return V,A,B
for k,m,n in [(2,2,2),(3,3,3),(4,4,4),(6,8,13),(10,10,10)]:
 V,A,B=build(k,m,n)
 print(k,m,n,'spectra max',max(abs(np.linalg.eigvals(B))),'abs max',max(abs(np.linalg.eigvals(abs(B)))),'neg,pos',int(sum(B.flatten() < -1e-9)),int(sum(B.flatten()>1e-9)),'absrows',max(np.sum(abs(B),axis=1)))
 if k==3:print(np.round(B,2))
