from fractions import Fraction as Q
from itertools import product
from math import prod
import json
R=[Q(s) for s in '6/5 5/4 4/3 3/2 5/3 2 12/5 5/2 3 10/3 15/4 4 5 6 20/3 15/2 10 12 15 20 30 60'.split()]

def mul(a,b,p):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
 return c

def trim(a):
 while len(a)>1 and a[-1]==0:a.pop()
 return a

def rem(a,b,p):
 a=trim(a[:]);b=trim(b[:]);inv=pow(b[-1],-1,p)
 while len(a)>=len(b) and a!=[0]:
  q=a[-1]*inv%p;d=len(a)-len(b)
  for i,x in enumerate(b):a[i+d]=(a[i+d]-q*x)%p
  trim(a)
 return a

def disc(a,b,c,d,p):
 terms=[(1,[b,b,c,c]),(-4,[a,c,c,c]),(-4,[b,b,b,d]),(-27,[a,a,d,d]),(18,[a,b,c,d])]
 out=[0]*max(sum(len(x)-1 for x in v)+1 for _,v in terms)
 for n,v in terms:
  q=[1]
  for f in v:q=mul(q,f,p)
  for i,x in enumerate(q):out[i]=(out[i]+n*x)%p
 return trim(out)

def branch(r,p):
 a=[36*r%p,-36%p];b=[-49*r%p,0,0,49%p];c=[14*r%p]+[0]*4+[-14%p];d=[-r%p]+[0]*6+[1]
 D=disc(a,b,c,d,p)
 if len(D)!=17:return None
 g,h=D,trim([i*D[i]%p for i in range(1,len(D))])
 while h!=[0]:g,h=h,rem(g,h,p)
 return D if len(g)==1 else None

def kernel(M,p):
 M=[r[:] for r in M]; n=len(M[0]);i=0; piv=[]
 for j in range(n):
  k=next((k for k in range(i,len(M)) if M[k][j]),None)
  if k is None:continue
  M[i],M[k]=M[k],M[i];a=pow(M[i][j],-1,p);M[i]=[a*x%p for x in M[i]]
  for k in range(len(M)):
   if k!=i:
    a=M[k][j];M[k]=[(x-a*y)%p for x,y in zip(M[k],M[i])]
  piv.append(j);i+=1
  if i==len(M):break
 K=[]
 for j in range(n):
  if j in piv:continue
  v=[0]*n;v[j]=1
  for i,k in enumerate(piv):v[k]=-M[i][j]%p
  K.append(v)
 return K

def check(r,j,p,D):
 uv=list(product(range(6),range(4)))
 M=[[pow(r,(u+j*v)//7,p)*prod(u-i for i in range(l))%p if (u+j*v)%7==h else 0 for u,v in uv] for h in range(7) for l in range(3)]
 K=kernel(M,p);assert len(K)==3
 # Generate projective points by normalizing the LAST nonzero coordinate;
 # compute kernel by row reduction (no divided differences).
 count=0;survive=0
 for t in [(u,v,1) for u,v in product(range(p),repeat=2)]+[(u,1,0) for u in range(p)]+[(1,0,0)]:
  B=[[0]*6 for _ in range(4)]
  for l,(u,v) in enumerate(uv):B[v][u]=sum(t[i]*K[i][l] for i in range(3))%p
  # Shared quartic discriminant formula; independent kernel and enumeration.
  a,b,c,d=B[::-1]; P=disc(a,b,c,d,p)
  if rem(P,D,p)==[0]:survive+=1
  count+=1
 return count,survive

rows=[]
for r in R:
 for j in range(2,6):
  for p in [11,13,17,19,23,29]:
   rr=r.numerator*pow(r.denominator,-1,p)%p;D=branch(rr,p)
   if D is None:continue
   n,s=check(rr,j,p,D);rows.append([str(r),j,p,n,s])
   if not s:break
  assert not s
print(json.dumps({'tests':sum(row[3] for row in rows),'excluded':88,'rows':rows},separators=(',',':')))
