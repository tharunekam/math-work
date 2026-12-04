from highrank_four import *
from slope_grid import small_mult
from math import comb

def cubic_prime_model(D,G):
 return [(4*x,8*y+(4 if D%2 else 0)) for x,y in G]

def eprime_point(v,r,s):
 D=v*(1-v);b=v*r**3
 assert b+(1-v)*s**3==1
 P=(-4*D*r*s,4*D*(2*b-1))
 assert P[1]**2==P[0]**3+16*D**2
 return P

def neg(P):return None if P is None else (P[0],-P[1])
def samecoset(D,P0,K,radius):
 vals={}
 def visit(i,P,remain,vec):
  if i==len(K):
   if P is None:return
   x,y=P;v=(y+4*D)/(8*D)
   if v in (0,1):return
   if v not in vals:vals[v]=(None,None,tuple(vec))
   return
  visit(i+1,P,remain,vec+[0])
  hi=lo=P
  for k in range(1,remain+1):
   hi=add(hi,K[i]);lo=add(lo,neg(K[i]))
   visit(i+1,hi,remain-k,vec+[k]);visit(i+1,lo,remain-k,vec+[-k])
 visit(0,P0,radius,[])
 return vals

def run(name,D,P0,K,radius):
 start=time.monotonic();B=samecoset(D,P0,K,radius)
 v=(P0[1]+4*D)/(8*D)
 assert all(root3(b/v) is not None and root3((1-b)/(1-v)) is not None for b in list(B)[:30])
 print('start',name,'v',v,'n_inputs',len(K),'radius',radius,'vertices',len(B),flush=True)
 t=compare(D,B,symmetric=False)
 print('end',name,dict(t),'sec',round(time.monotonic()-start,2),flush=True)

def seed_parameters(lower,upper):
 L=[F(x) for x in lower];U=[F(x) for x in upper]
 assert all(U[i]**3-L[i]**3==U[0]**3-L[0]**3 for i in (1,2))
 v=(L[2]**3-L[0]**3)/(L[2]**3-L[1]**3);D=v*(1-v)
 p0=eprime_point(v,F(1),F(1))
 p1=eprime_point(v,L[1]/L[0],L[2]/L[0]);p2=eprime_point(v,U[1]/U[0],U[2]/U[0])
 return v,D,p0,[add(p1,neg(p0)),add(p2,neg(p0)),small_mult(p0,3)]
if __name__=='__main__':
 import sys
 mode=sys.argv[1];R=int(sys.argv[2])
 if mode=='high':
  for D,G in get_data().items():
   if len(sys.argv)>3 and D!=int(sys.argv[3]):continue
   basis=cubic_prime_model(D,G);assert all(y*y==x**3+16*D**2 for x,y in basis)
   # Fix an actual nontrivial weighted class; skip equality class if necessary.
   p0=next(P for P in basis if root3((P[1]+4*D)/(4*D-P[1])) is None)
   run('weighted-record-'+str(D),D,p0,[small_mult(P,3) for P in basis],R)
 elif mode=='small':
  bases={
   F(1,3):[('-8/9','8/27')],F(1,4):[('-3/4','3/8')],
   F(2,5):[('-24/25','24/125'),('-4/5','16/25')],
   F(3,7):[('-48/49','48/343')],
   F(471211,317547):[('475825098112/93366756675','1757853362416476416/148241667409381125'),('169662679548544/36915434150625','249639276806065922444032/24323949639074172515625')]}
  for v,p in bases.items():
   D=v*(1-v);P0=eprime_point(v,F(1),F(1));G=[(F(x),F(y)) for x,y in p]
   assert all(y*y==x**3+16*D**2 for x,y in G)
   run('weighted-simple-'+str(v),D,P0,[small_mult(P,3) for P in G],R)
 elif mode=='seed':
  v,D,p0,K=seed_parameters([F(9),F(1),F(183,14)],[F(12),F(10),F(207,14)])
  run('weighted-999',D,p0,K,R)
