import sys,json,math,itertools
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
n=17;K=1<<n
ex=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220,275,335,405,485]
ps=list(itertools.combinations(range(n),2));ts=list(itertools.combinations(range(n),3));w=len(ps)+n
pm=np.array([(1<<a)|(1<<b) for a,b in ps]);tm=np.array([sum(1<<a for a in t) for t in ts]);vm=np.array([1<<a for a in range(n)])
size=np.array([i.bit_count() for i in range(K)],dtype=np.int16)
cap1=np.array([ex[int(s)+1] for s in size],dtype=np.int16)
cap2=np.array([ex[int(s)+2] if s<17 else 20000 for s in size],dtype=np.int16)
def zeta(a):
 for i in range(n):
  k=1<<i;v=a.reshape(-1,2*k);v[:,k:]+=v[:,:k]
 return a
def solve(i,base,cap):
 hc=np.zeros(K,dtype=np.int16);hc[tm]=[(base>>z)&1 for z in range(len(tm))];zeta(hc)
 tightened={}
 r1=2*(cap1-hc);r2=cap2-hc
 def localTables():
  masks=[];subsets=[];coeffs=[];bounds=[]
  for k in (3,4,5):
   tab=np.load(f'joint-small-local{k}.npy')
   pattern=[]
   for R in range(1<<k):
    if R.bit_count()>=2:
     pattern.extend((R,f) for f in (1,2,3))
   pattern.append((0,0))
   idsU=np.array([r for r,f in pattern]);cf=np.array([f for r,f in pattern])
   for T in itertools.combinations(range(n),k):
    s=sum(1<<t for t in T)
    code=sum(1<<j for j,U in enumerate(itertools.combinations(T,3)) if (base>>tindex[U])&1)
    rem=np.array([sum(1<<T[j] for j in range(k) if r>>j&1) for r in range(1<<k)])
    masks.extend([s]*len(pattern));subsets.extend(rem[idsU]);coeffs.extend(cf);bounds.extend(tab[code,idsU,cf])
  return np.array(masks,dtype=np.int32),np.array(subsets,dtype=np.int32),np.array(coeffs,dtype=np.int16),np.array(bounds,dtype=np.int16)
 tindex={t:j for j,t in enumerate(ts)}
 LS,LR,LW,LU=localTables()
 def make(key):
  typ,mask=key
  if typ==3:return np.r_[((pm&LS[mask])==pm),LW[mask]*((vm&LR[mask])==vm)],int(LU[mask])
  if typ==0:return np.r_[((pm&mask)==pm),np.zeros(n)],int(r1[mask])
  if typ==1:return np.r_[((pm&mask)==pm),((vm&mask)==vm)],int(r2[mask])
  row=np.zeros(w);a,b=ps[mask];row[mask]=row[len(ps)+a]=row[len(ps)+b]=1;return row,3
 basekeys=[(2,x) for x in range(len(ps))]+[(0,int(z)) for z in tm if r1[z]==4]
 basekeys+=[(0,K-1)]+[(1,int(v)) for v in np.flatnonzero(size==16)]
 calls=0;leaves=[];unresolved=0;depthMax=0
 def visit(fixed,rootkeys):
  nonlocal calls,unresolved,depthMax
  calls+=1;depthMax=max(len(fixed),depthMax)
  if calls>cap:unresolved+=1;return {'hold':'node_limit'}
  bounds=[(0,2)]*len(ps)+[(0,1)]*n
  for j,x in fixed:bounds[j]=(x,x)
  keys=rootkeys.copy()
  for turn in range(45):
   v=[make(key) for key in keys];A=csr_matrix(np.array([x[0] for x in v],dtype=float));rhs=np.array([x[1] for x in v])
   opt=linprog(-np.ones(w),A_ub=A,b_ub=rhs,bounds=bounds,method='highs',options={'time_limit':15})
   if not opt.success:unresolved+=1;return {'hold':opt.message}
   D=1000000
   weights=[(key,math.ceil(max(0,-lam)*D)) for key,lam in zip(keys,opt.ineqlin.marginals) if lam< -1e-10]
   cov=np.zeros(w,dtype=np.int64);cost=0
   for key,u in weights:
    row,b=make(key);cov+=row.astype(np.int64)*u;cost+=u*b
   slack=D-cov;cost+=sum(int(max(a*z,b*z)) for (a,b),z in zip(bounds,slack))
   if cost<170*D:
    leaf={'fixed':fixed,'weights':weights,'D':D,'upper':cost}
    leaves.append(leaf);return {'proved_leaf':len(leaves)-1}
   x=opt.x;a=np.zeros(K);a[pm]=x[:len(ps)];zeta(a);b=np.zeros(K);b[vm]=x[len(ps):];zeta(b)
   v1=a-r1;v2=a+b-r2;local=a[LS]+LW*b[LR]-LU; V=np.r_[v1,v2,local];bad=np.flatnonzero(V>2e-7)
   if len(bad):
    top=bad[np.argsort(V[bad])[-180:]];add={((int(v)//K,int(v)%K) if int(v)<2*K else (3,int(v)-2*K)) for v in top}-set(keys)
    if not add:unresolved+=1;return {'hold':'numerical repetition'}
    keys+=sorted(add);continue
   # Strong branch only on shared-neighbor bits, whose two choices preserve
   # feasibility of the zero X solution; all branch decisions are integral.
   free=[j for j in range(len(ps),w) if 1e-6<x[j]<1-1e-6]
   if not free:unresolved+=1;return {'hold':'no fractional S','bound':-opt.fun,'chosen_S':[j-len(ps) for j in range(len(ps),w) if x[j]>.99]}
   j=min(free,key=lambda j:abs(x[j]-.5))
   # All previous cuts remain valid for both children, including inactive ones.
   return {'branch':j,'zero':visit(fixed+[(j,0)],keys),'one':visit(fixed+[(j,1)],keys)}
  unresolved+=1;return {'hold':'separation_limit'}
 tree=visit([],basekeys)
 result={'row':i,'complete':unresolved==0,'unresolved':unresolved,'nodes':calls,'leaves':len(leaves),'maxdepth':depthMax}
 Path(f'plainlocal19-row{i}.json').write_text(json.dumps({'summary':result,'ex':ex,'base':str(base),'tightened_orders':list(tightened),'tree':tree,'leaves':leaves},separators=(',',':'))+'\n')
 return result
data=[int(s) for s in Path('published17masks.txt').read_text().splitlines()]
for i in map(int,sys.argv[2:]):print(json.dumps(solve(i,data[i],int(sys.argv[1]))),flush=True)
