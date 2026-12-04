"""Independent Jacobian-coordinate reduction certificates for the moving (1,4,16) family."""
from itertools import product
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'algebra2'))
from index_sixteen_verify import jadd,jmul,O,jeq

def affine(P,p):
 if not P[2]:return None
 x,y,z=P;i=pow(z,-1,p)
 return x*i*i%p,y*i**3%p
def neg(P,p):return (P[0],-P[1]%p,P[2])
def mul(P,k,p):return jmul(abs(k),neg(P,p) if k<0 else P,p)
def seed(p,u):
 try:
  lo,hi=1,u;pts=[]
  for j in range(5):
   if j in (0,2,4):pts.append((lo,hi))
   if j==4:break
   a,b=lo**3%p,hi**3%p
   d=pow((a+b)%p,-1,p)
   lo,hi=hi*(2*a-b)*d%p,lo*(2*b-a)*d%p
  (l,r),(L,R),(ll,rr)=pts
  gap=(r**3-l**3)%p
  if not gap or not r:return
  assert all((s**3-q**3)%p==gap for q,s in pts)
  v=(ll**3-l**3)*pow((ll**3-L**3)%p,-1,p)%p;D=v*(1-v)%p
  if not D:return
  def pt(a,b):
   a%=p;b%=p;w=v*a**3%p
   assert (w+(1-v)*b**3)%p==1
   return (-4*D*a*b%p,4*D*(2*w-1)%p,1)
  P=pt(1,1);Q=pt(L,ll);V=pt(R*pow(r,-1,p),rr*pow(r,-1,p))
  if Q[1]==P[1]:return
  return [P,Q,V],D
 except ValueError:return

def mat_rank(A,l):
 a=[list(r) for r in A];h=0
 for j in range(len(a[0])):
  k=next((i for i in range(h,len(a)) if a[i][j]%l),None)
  if k is None:continue
  a[h],a[k]=a[k],a[h];z=pow(a[h][j],-1,l)
  a[h]=[n*z%l for n in a[h]]
  for i in range(len(a)):
   if i!=h:a[i]=[(n-a[i][j]*m)%l for n,m in zip(a[i],a[h])]
  h+=1
 return h

def generic_cases():
 # Degree=765*(p²+a²+b²)-45*(p+a+b)²; positive eigenvalue at least 630.
 items=set(); controls={(0,0,0),(1,0,0),(0,1,0)}
 for n,a,b in product(range(-3,4),repeat=3):
  if (n+a+b-1)%3:continue
  if 765*(n*n+a*a+b*b)-45*(n+a+b)**2>8268:continue
  items.add((a,b,(n+a+b-1)//3))
 original=len(items); cert={}
 for p in (43,67,79,97,109,127,139,151,163):
  for u in range(1,p):
   data=seed(p,u)
   if not data:continue
   (P,Q,V),D=data
   for idx in sorted(items-controls):
    a,b,k=idx; X=O
    for T,n in zip((P,Q,V),(1-a-b+3*k,a,b)):X=jadd(X,mul(T,n,p),p)
    X=affine(X,p)
    if X is None or X[1]==P[1]:continue
    f=(X[1]-P[1])*pow(Q[1]-P[1],-1,p)%p
    if pow(f,(p-1)//3,p)!=1:cert[idx]=(p,u,f);items.remove(idx)
   if items==controls:break
  if items==controls:break
 assert items==controls
 print("degree-bound admissible integral triples",original,"controls",sorted(items),"all others individually eliminated using",sorted(set(a for a,b,v in cert.values())))
 out=Path(__file__).with_name('function_field_noncubes.tsv')
 out.write_text('a b k p u noncube_value\n'+'\n'.join(' '.join(map(str,(*t,*c))) for t,c in sorted(cert.items()))+'\n')

def sat():
 raw=[(2,17,4,[1,0,1]),(2,17,10,[0,1,1]),(2,29,3,[0,0,1]),(3,23,3,[0,1,2,1]),(3,23,15,[1,0,1,1]),(5,29,3,[1,4,4]),(5,29,4,[1,4,1]),(5,29,18,[1,1,4]),(17,101,2,[1,15,1]),(17,101,3,[1,16,1]),(17,101,4,[1,8,8])]
 mats={l:[] for l in (2,3,5,17)}
 for t in (4,5):
  s,D=seed(43,t);s+=[(0,4*D%43,1)]
  logs={pow(3,14*k,43):k for k in range(3)}
  vals=[logs[pow((q[1]+4*D)%43,14,43)] for q in s];mats[3].append(vals)
 assert mats[3]==[[1,1,1,1],[2,2,2,1]]
 for ell,p,t,row in raw:
  s,D=seed(p,t)
  if ell==3:s+=[(0,4*D%p,1)]
  vals=[jmul((p+1)//ell,q,p) for q in s];J=next(q for q in vals if q[2])
  assert not jmul(ell,J,p)[2] and all(jeq(q,jmul(i,J,p),p) for i,q in zip(row,vals))
  mats[ell].append(row)
 assert [mat_rank(mats[l],l) for l in mats]==[3,4,3,3]
 print('all 13 saturation rows verified independently; full ranks 3,4,3,3 at ell=2,3,5,17.')
 for t,J,row in [(4,(24,11),[1,17,4]),(5,(18,40),[1,14,1]),(9,(36,31),[1,9,17])]:
  (P,Q,V),D=seed(43,t);vals=[jadd(q,neg(P,43),43) for q in (Q,V)]+[jmul(3,P,43)]
  assert jmul(19,J+(1,),43)[2]==0 and all(jeq(q,jmul(i,J+(1,),43),43) for q,i in zip(vals,row))
 print("all three mod-19 independence rows verified (determinant -63).")

if __name__=='__main__':generic_cases();sat()
