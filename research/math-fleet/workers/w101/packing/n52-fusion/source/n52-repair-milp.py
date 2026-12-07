import sys,json,math
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
rows=np.loadtxt(sys.argv[1],dtype=int).tolist();delta=int(sys.argv[2]);mode=sys.argv[3];S=math.isqrt(sum(n*(n+1) for n,*_ in rows));N=len(rows)
assert sum(n*(n+1) for n,*_ in rows)==S*S and len({r[0] for r in rows})==N
lb=[];ub=[]
for n,x,y,w,h in rows:
 lb.extend([max(0,x-delta),max(0,y-delta),w-n if mode=='fixed' or (mode=='small' and n>28) else 0]);ub.extend([min(S-n,x+delta),min(S-n,y+delta),w-n if mode=='fixed' or (mode=='small' and n>28) else 1]);
terms=[];rhs=[]
def le(d,v):terms.append(d);rhs.append(v)
for i,(n,x,y,w,h) in enumerate(rows):le({3*i:1,3*i+2:1},S-n);le({3*i+1:1,3*i+2:-1},S-n-1)
for i in range(N):
 for j in range(i+1,N):
  options=[];guaranteed=False
  for a,b in [(i,j),(j,i)]:
   n=rows[a][0]
   for axis in (0,1):
    u=3*a+axis;v=3*b+axis;r=3*a+2;coef=1 if axis==0 else -1;size=n+axis
    minexpr=lb[u]-ub[v]+(lb[r] if coef==1 else -ub[r])+size
    maxexpr=ub[u]-lb[v]+(ub[r] if coef==1 else -lb[r])+size
    if maxexpr<=0:guaranteed=True
    if minexpr<=0:options.append(({u:1,v:-1,r:coef},size,maxexpr))
  if guaranteed:continue
  if not options:print('No possible separation',i,j);sys.exit(0)
  if len(options)==1:
   d,s,m=options[0];le(d,-s);continue
  ds={}
  for d,s,m in options:
   assert m>0;k=len(lb);lb.append(0);ub.append(1);d[k]=m;le(d,m-s);ds[k]=-1
  le(ds,-1)
r=[];c=[];data=[]
for i,d in enumerate(terms):
 for j,v in d.items():r.append(i);c.append(j);data.append(v)
A=coo_matrix((data,(r,c)),shape=(len(rhs),len(lb))).tocsr();print('vars',len(lb),'constraints',len(rhs),flush=True)
x=milp(np.zeros(len(lb)),integrality=np.ones(len(lb)),bounds=Bounds(lb,ub),constraints=LinearConstraint(A,-np.inf,rhs),options={'time_limit':15,'mip_rel_gap':0});print(x.status,x.message,flush=True)
if x.x is not None:
 sol=[];grid=np.zeros((S,S),dtype=int)
 for i,(n,*_) in enumerate(rows):
  a,b,z=map(lambda q:int(round(q)),x.x[3*i:3*i+3]);w=n+z;h=n+1-z;assert z in [0,1] and 0<=a<=S-w and 0<=b<=S-h;grid[b:b+h,a:a+w]+=1;sol.append([n,a,b,w,h]);
 assert np.all(grid==1);print('VERIFIED EXACT WITNESS',json.dumps(sol))
