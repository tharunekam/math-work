"""Construct a hyperbolic basis for each diagonal polar form, independently of the maximal-space search."""
from pathlib import Path
import itertools,numpy as np
def basis(rows):
 a=[v.copy()%3 for v in rows];z=[];r=0
 for k in range(len(rows[0])):
  pivot=next((j for j in range(r,len(a)) if a[j][k]),None)
  if pivot is None:continue
  a[r],a[pivot]=a[pivot],a[r];a[r]=a[r]*a[r][k]%3
  for j in range(len(a)):
   if j!=r:a[j]=(a[j]-a[j][k]*a[r])%3
  r+=1
 return a[:r]
def witt(n,sign):
 diag=np.ones(n,dtype=int);diag[-1]=2 if sign else 1
 def inner(u,v):return int((u*diag)@v%3)
 U=list(np.eye(n,dtype=int));E=[];F=[]
 while len(U)>1:
  e=None
  # Enumerating short combinations first merely speeds the isotropic vector choice.
  for k in range(1,len(U)+1):
   for I in itertools.combinations(range(len(U)),k):
    for s in itertools.product((1,2),repeat=k-1):
     x=sum(c*U[i] for c,i in zip((1,*s),I))%3
     if inner(x,x)==0:e=x;break
    if e is not None:break
   if e is not None:break
  if e is None:break
  f=next(u*inner(u,e)%3 for u in U if inner(u,e))
  f=(f+inner(f,f)*e)%3
  assert inner(e,f)==1 and inner(e,e)==inner(f,f)==0
  E.append(e);F.append(f)
  U=basis([(u-inner(u,f)*e-inner(u,e)*f)%3 for u in U])
 B=np.array([*E,*F,*U]);w=len(E);G=B@(B*diag).T%3
 ref=np.zeros((n,n),dtype=int);ref[:w,w:2*w]=np.eye(w,dtype=int);ref[w:2*w,:w]=np.eye(w,dtype=int)
 if len(U):ref[-1,-1]=inner(U[0],U[0])
 assert np.array_equal(G,ref) and len(U)<2
 return B,int(ref[-1,-1] if len(U) else 0)
tokens=iter(map(int,Path('max-isotropic-284.txt').read_text().split()));parts=[]
while True:
 h=next(tokens,None)
 if h is None:break
 m=[h,*itertools.islice(tokens,8)];shape,signs,neg,n,r,sign,w,dim,rad=m
 blocks=list(itertools.islice(tokens,24));A=np.array(list(itertools.islice(tokens,(rad+r)*n))).reshape(rad+r,n)
 T,g=witt(r,sign);assert r==2*w+(g!=0)
 parts.append(' '.join(map(str,[shape,signs,neg,n,r,g,w,dim,rad,*blocks,*A[:rad].ravel(),*(T@A[rad:]%3).ravel()])))
Path('witt-models-284.txt').write_text('\n'.join(parts)+'\n')
print(len(parts))
