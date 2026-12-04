"""Vary two whole original columns independently around a certified eight-entry near-square."""
from near_axis import *
from product import box_points
import numpy as np
def axis(top,other,c):
 D=sum(z**3 for z in top);d=D-top[c]**3
 a,b=[z for k,z in enumerate(top) if k!=c];A,B=other
 def pt(u,v):
  u,v=F(u),F(v);assert u**3+v**3==d
  return (12*d/(u+v),36*d*(u-v)/(u+v))
 return d,[pt(a,b),pt(A,B)]
def solve(M,t,h,B):
 hole=next((i,j) for i in range(3) for j in range(3) if not M[i][j])
 if h==hole[0]:return
 last=hole[1];l,r=[k for k in range(3) if k!=last];k1,k2=[k for k in range(3) if k!=h];top=M[h];T=sum(z**3 for z in top)
 columns=[axis(top,[M[k1][c],M[k2][c]],c) for c in (l,r)]
 vs=list(cart(range(-B,B+1),repeat=2));K=len(vs)
 loc=[];eq=np.ones((2,K),bool)
 for p0 in primerange(7,900):
  p=int(p0)
  if p%3!=1 or any(d%p==0 for d,G in columns):continue
  cres={pow(z,3,p) for z in range(p)};cubes=np.array([j in cres for j in range(p)],bool);vs_p=[]
  for a,(d,G) in enumerate(columns):
   gs=[reduce_pt(P,p) for P in G];pts=box_points(gs,B,p);sym={None,gs[0],neg(gs[0],p)}
   eq[a]&=np.fromiter((P in sym for P in pts),bool,count=K)
   row=np.full((K,2),p,dtype=np.int32)
   for k,P in enumerate(pts):
    if P is None or not P[0]:continue
    x,y=P;s=pow(6*x,-1,p)
    row[k,0]=pow((36*d+y)*s,3,p);row[k,1]=pow((36*d-y)*s,3,p)
   # The second generator is the actual partial published column, in row order.
   k=vs.index((0,1));assert tuple(row[k])==(pow(M[k1][(l,r)[a]],3,p),pow(M[k2][(l,r)[a]],3,p))
   vs_p.append(row)
  loc.append((p,cubes,*vs_p))
  if len(loc)==24:break
 assert len(loc)==24
 alive=np.ones((K,K),bool);invalid=[]
 for a,(d,G) in enumerate(columns):
  bad=[]
  for k in np.nonzero(eq[a])[0]:
   if exact_at(G,vs[int(k)]) in (None,G[0],neg(G[0],None)):bad.append(int(k))
  invalid.append(len(bad))
  if a:alive[:,bad]=False
  else:alive[bad,:]=False
 before=int(alive.sum());controls=0
 for p,cu,L,R in loc:
  m=(L[:,0,None]==p)|(R[None,:,0]==p)
  for k in range(2):alive&=m|cu[(T%p-L[:,k,None]-R[None,:,k])%p]
  for ii in (k1,k2):
   if ii!=hole[0]:assert cu[(T-pow(M[ii][l],3,p)-pow(M[ii][r],3,p))%p];controls+=1
 @lru_cache(None)
 def val(a,k):
  d,G=columns[a];P=exact_at(G,vs[k])
  if P is None or not P[0]:return None
  x,y=P;return (36*d+y)/(6*x),(36*d-y)/(6*x)
 cats=Counter();wins=[]
 for i,j in zip(*np.nonzero(alive)):
  left,right=val(0,int(i)),val(1,int(j))
  if left is None or right is None:cats['pole']+=1;continue
  if min(*left,*right)<=0:cats['nonpositive']+=1;continue
  rest=[cube_root(T-u**3-v**3) for u,v in zip(left,right)]
  if None in rest:cats['forced_not_two_cubes']+=1;continue
  out=[list(rr) for rr in M]
  for k,row in enumerate([k1,k2]):out[row][l]=left[k];out[row][r]=right[k];out[row][last]=rest[k]
  if len({x for rr in out for x in rr})!=9:cats['repetition']+=1;continue
  win=verify({'kind':'semimagic_roots','roots':[[str(z) for z in rr] for rr in out]});wins.append(win);cats['full']+=1;print('FULL',win,flush=True)
 return dict(t=t,h=h,invalid_axes=invalid,considered=before,primes=[z[0] for z in loc],controls=controls,exact=dict(cats),wins=wins)
if __name__=='__main__':
 B=int(sys.argv[1]);lines=[l for l in (here/'sum_atlas60000.log').read_text().splitlines() if l.startswith('eight ')];out=[]
 for i,line in enumerate(lines):
  M=[0 if v=='?' else int(v) for v in line.split()[1:]];M=[M[k:k+3] for k in (0,3,6)]
  for t in [0,1]:
   for h in range(3):
    r=solve(M if not t else list(zip(*M)),t,h,B)
    if r:out.append(dict(seed=i,**r))
  if i%24==0:print('seed',i,'wins',sum(len(r['wins']) for r in out),flush=True)
 o=dict(B=B,seeds=len(lines),runs=out,total_eligible=sum(r['considered'] for r in out),wins=sum(len(r['wins']) for r in out));(here/('near_original_join'+str(B)+'.json')).write_text(json.dumps(o,separators=(',',':'))+'\n');print(o['total_eligible'],o['wins'])
