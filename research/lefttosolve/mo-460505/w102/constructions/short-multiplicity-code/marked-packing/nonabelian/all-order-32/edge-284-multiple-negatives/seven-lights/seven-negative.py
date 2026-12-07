from itertools import combinations,product
from collections import Counter
def ga(A):
 r=0
 for j in range(len(A[0])):
  p=next((i for i in range(r,len(A)) if A[i][j]%3),None)
  if p is None:continue
  A[r],A[p]=A[p],A[r];A[r]=[v*A[r][j]%3 for v in A[r]]
  for i in range(r+1,len(A)):A[i]=[(u-A[i][j]*v)%3 for u,v in zip(A[i],A[r])]
  r+=1
 return r
def canon(v):
 v=tuple(x%3 for x in v)
 return min(v,tuple(-x%3 for x in v))
def exterior(a,b):
 return [canon([x+c*y for x,y in zip(a,b)]) for c in (1,2)]
def diag(V):
 d=len(V[0]);A=[[sum(x[i]*x[j] for x in V)%3 for j in range(d)] for i in range(d)]
 r=ga([row.copy() for row in A])
 if r!=2:return r,0
 det=next((A[i][i]*A[j][j]-A[i][j]**2)%3 for i,j in combinations(range(d),2) if (A[i][i]*A[j][j]-A[i][j]**2)%3)
 return r,det
bas=[tuple(int(i==j) for i in range(4)) for j in range(4)]
rays=sorted({canon(v) for v in product(range(3),repeat=4) if sum(x!=0 for x in v)>2})
cnt=Counter()
for L in combinations(rays,3):
 S=bas+list(L)
 if any(z in S for a,b in combinations(S,2) for z in exterior(a,b)):continue
 cnt[diag(S)]+=1
print('negative 7-cap completions at a basis',cnt)
for l in open('surviving-positives.txt'):
 i,w,d,*z=map(int,l.split())
 if i==8:print('type one',w,diag([tuple(t//3**j%3 for j in range(d)) for t in z]))
