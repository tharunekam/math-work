from fractions import Fraction as Q
from itertools import product
from math import prod
import json
R=[Q(s) for s in '6/5 5/4 4/3 3/2 5/3 2 12/5 5/2 3 10/3 15/4 4 5 6 20/3 15/2 10 12 15 20 30 60'.split()]

def mul(a,b,p):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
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
 # a Z^3+b Z^2+c Z+d
 terms=[(1,[b,b,c,c]),(-4,[a,c,c,c]),(-4,[b,b,b,d]),(-27,[a,a,d,d]),(18,[a,b,c,d])]
 out=[0]*max(1,max(sum(len(x)-1 for x in v)+1 for _,v in terms))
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

def basis(r,j,p):
 out=[]
 for h in range(7):
  group=[(u,v) for u in range(6) for v in range(4) if (u+j*v)%7==h]
  if len(group)<=3:continue
  assert len(group)==4 and len({u for u,v in group})==4
  M=[[0]*6 for v in range(4)]
  for u,v in group:
   M[v][u]=pow(pow(r,(u+j*v)//7,p)*prod(u-U for U,V in group if U!=u)%p,-1,p)
  for l in range(3):
   assert sum(M[v][u]*pow(r,(u+j*v)//7,p)*prod(u-i for i in range(l)) for u,v in group)%p==0
  out.append(M)
 assert len(out)==3
 return out

def run():
 remaining={(str(r),j) for r in R for j in range(1,7)}; results=[]
 for p in [11,13,17,19,23,29]:
  for r in R:
   rr=r.numerator*pow(r.denominator,-1,p)%p; D=branch(rr,p)
   if D is None:continue
   for j in range(1,7):
    if (str(r),j) not in remaining:continue
    M=basis(rr,j,p); survivors=[];count=0
    # One representative per projective point.
    for t in [(1,u,v) for u,v in product(range(p),repeat=2)]+[(0,1,v) for v in range(p)]+[(0,0,1)]:
     count+=1
     c=[[sum(t[i]*M[i][v][u] for i in range(3))%p for u in range(6)] for v in range(4)]
     if rem(disc(*c[::-1],p),D,p)==[0]:survivors.append(t)
    results.append([str(r),j,p,count,len(survivors),survivors])
    if not survivors:remaining.remove((str(r),j))
  if not remaining:break
 print(json.dumps({'tests':sum(row[3] for row in results),'excluded':132-len(remaining),'remaining':sorted(remaining),'rows':results},separators=(',',':')))
if __name__=='__main__':run()
