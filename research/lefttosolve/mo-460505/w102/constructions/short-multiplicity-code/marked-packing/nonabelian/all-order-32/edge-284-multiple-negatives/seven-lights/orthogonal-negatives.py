"""Recover the seven negative columns when the positive covariance has rank six or seven."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
import numpy as np

def rr(A):
 z=A.copy()%3;p=[];r=0
 for j in range(z.shape[1]):
  c=np.flatnonzero(z[r:,j])
  if not len(c):continue
  k=r+c[0];z[[r,k]]=z[[k,r]]
  z[r]=z[r]*z[r,j]%3
  for h in range(len(z)):
   if h!=r:z[h]=(z[h]-z[h,j]*z[r])%3
  p.append(j);r+=1
  if r==len(z):break
 return p,z

def inverse(A):
 n=len(A);m=np.hstack([A,np.eye(n,dtype=np.int16)])
 piv,B=rr(m)
 if piv!=list(range(n)):return None
 return B[:,n:]

def det(A):
 A=A.copy()%3;v=1;r=0
 for j in range(len(A)):
  h=np.flatnonzero(A[r:,j])
  if not len(h):return 0
  p=r+h[0]
  if p!=r:A[[p,r]]=A[[r,p]];v=-v
  q=A[r,j];v=v*q%3
  for i in range(r+1,len(A)):A[i]=(A[i]-A[i,j]*q*A[r])%3
  r+=1
 return int(v%3)

def row_masks(matrix):
 return [int.from_bytes(row,'little') for row in np.packbits(matrix,axis=1,bitorder='little')]
def bitindices(S):
 while S:
  z=S&-S;yield z.bit_length()-1;S-=z
def cliques(S,need,nbr,lst=()):
 if not need:yield lst;return
 while S.bit_count()>=need:
  a=S&-S;S-=a;i=a.bit_length()-1
  yield from cliques(S&nbr[i],need-1,nbr,lst+(i,))
def signed_cliques(S,need,nbr1,nbr2,target):
 if not need:yield ();return
 def inner(S1,S2,n,h):
  if not n:yield h;return
  while (S1|S2).bit_count()>=n:
   a=(S1|S2)&-(S1|S2);i=a.bit_length()-1
   if S1&a:
    S1-=a;r1=nbr1[i] if target==1 else nbr2[i];r2=nbr2[i] if target==1 else nbr1[i]
   else:
    S2-=a;r1=nbr2[i] if target==1 else nbr1[i];r2=nbr1[i] if target==1 else nbr2[i]
   yield from inner(S1&r1,S2&r2,n-1,h+(i,))
 while S.bit_count()>=need:
  a=S&-S;S-=a;i=a.bit_length()-1
  U,V=(nbr1[i],nbr2[i]) if target==1 else (nbr2[i],nbr1[i])
  yield from inner(S&U,S&V,need-1,(i,))

coords=np.array([[(a//3**j)%3 for j in range(7)]for a in range(2187)],dtype=np.int16)
def recover(positive,allowed,r):
 X=coords[positive];C=X.T@X%3;I=next(I for I in combinations(range(7),r)if det(C[np.ix_(I,I)]))
 ci=inverse(C[np.ix_(I,I)]);d=det(ci)
 if r==7 and d!=1:return
 L=np.array(allowed);Z=coords[L];Z0=Z[:,I]
 keep=np.all((Z0@ci@C[list(I),:]-Z)%3==0,axis=1);L=L[keep];Z=Z[keep];Z0=Z0[keep]
 Q=Z0@ci@Z0.T%3
 diag=Q.diagonal().copy()
 nbr=[row_masks(Q==k) for k in range(3)]
 masks=[sum(1<<int(i) for i in np.flatnonzero(diag==k))for k in range(3)]
 Sgroup=[0] if r==7 else ([4,7] if d==1 else [5])
 for support in Sgroup:
  for outside in cliques(masks[1],7-support,nbr[0]):
   if support==0:
    rows=[outside]
   else:
    inv=1 if support%3==1 else 2
    target=(-inv)%3;S=masks[(1-inv)%3]
    for j in outside:S &= nbr[0][j]
    rows=(outside+inside for inside in signed_cliques(S,support,nbr[1],nbr[2],target))
   for ks in rows:
    A=Z[list(ks)]
    assert np.array_equal(A.T@A%3,C)
    yield [int(L[i])for i in ks]

def main():
 target=int(sys.argv[1]);tot=Counter();sources=Path('positive-gram-frontier.txt').read_text().splitlines();allow=Path('negative-domains.txt').read_text().splitlines()
 with open('negative-factor-'+str(target)+'.txt','w') as out:
  for i,line in enumerate(sources):
   shape,word,dim,r,*marks=map(int,line.split());j,*domain=map(int,allow[i].split());assert j==i
   if r!=target:continue
   tot['cores']+=1
   for extras in recover(marks,domain,r):
    tot['factorizations']+=1;print(i,shape,word,*marks,*extras,file=out)
 print(target,dict(tot))
if __name__=='__main__':main()
