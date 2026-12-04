"""Exact group augmentation of explicit triples and previously verified square inputs."""
from pell_ec import Curve,point
from fractions import Fraction as F
from math import isqrt
import json,sys,time


def candidates(a,b,c,xs,bound):
 C=Curve(a,b,c);bases=[point(x,a,b,c) for x in [0,*xs]]
 roots=[-a*b,-a*c,-b*c]
 tors=[(e,(e-roots[(k+1)%3])*(e-roots[(k+2)%3])) for k,e in enumerate(roots)]
 ms=[]
 for P in bases:
  m={0:None}
  for i in range(1,bound+1):
   m[i]=C.add(m[i-1],P);m[-i]=C.neg(m[i])
  ms.append(m)
 vals=set(xs);count=0;seen=set()
 def check(P):
  nonlocal count
  if not P or P[0] in seen:return
  X=P[0];seen.add(X);count+=1
  translated=[X]+[e+k/(X-e) for e,k in tors if X!=e]
  for X in translated:
   x=X/C.d
   if x.denominator!=1 or x<=0:continue
   n=int(x)
   if n not in vals:
    val=(a*n+1)*(b*n+1)*(c*n+1)
    assert isqrt(val)**2==val
    vals.add(n)
 def visit(at,remain,P,nonzero):
  if at==len(ms) or remain==0:
   check(P);return
  for z in range(-remain if nonzero else 0,remain+1):
   Q=P if z==0 else C.add(P,ms[at][z])
   visit(at+1,remain-abs(z),Q,nonzero or z!=0)
 visit(0,bound,None,False)
 return dict(triple=[a,b,c],radius=bound,original=xs,distinct_pretranslation_x=count,
             all_positive=sorted(vals),new=sorted(vals-set(xs)))

if __name__=='__main__':
 file,mode,radius,output=sys.argv[1:5];rows=[]
 for line in open(file):
  a,b,c,k,*xs=map(int,line.split());assert len(xs)==k
  if mode=='four' and (a,b,c) not in [(8,11,820091),(8,35,770883),(5,77,246867),(8,17,198449)]:continue
  r=candidates(a,b,c,xs,int(radius));rows.append(r)
  print(json.dumps(r),flush=True)
 open(output,'w').write(json.dumps(rows,indent=2)+'\n')
