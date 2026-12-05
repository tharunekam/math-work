import sys,json,math,itertools,argparse,time,os,hashlib
from functools import lru_cache
from pathlib import Path
import numpy as np
def fingerprint(edges,moment2,moment3):
 return (edges.astype(np.int64)<<45)+(moment2.astype(np.int64)<<26)+moment3.astype(np.int64)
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
def prepare_local():
 """The geometry is shared by every parent. Only each induced triple pattern changes."""
 tindex={t:j for j,t in enumerate(ts)}
 ls=[];lr=[];lw=[];groups=[]
 for k in (3,4,5,6):
  sets=list(itertools.combinations(range(n),k))
  tab=np.load(f'joint-small-local{k}'+('all' if k==6 else '')+'.npy',mmap_mode='r')
  pattern=([(r,h) for r in range(1<<k) if r.bit_count()>=2 for h in (1,2,3)]+[(0,0)]) if k<6 else [((1<<6)-1,h) for h in range(5)]
  rs=np.array([r for r,h in pattern],dtype=np.int16)
  hs=np.array([h for r,h in pattern],dtype=np.int16)
  locals_=np.array([[tindex[t] for t in itertools.combinations(T,3)] for T in sets],dtype=np.int16)
  groups.append((tab,rs,hs,locals_,1<<np.arange(locals_.shape[1],dtype=np.int32)))
  points=1<<np.array(sets,dtype=np.int32)
  sub=((rs[:,None]>>np.arange(k))&1).astype(np.int32)
  ls.append(np.repeat(points.sum(axis=1,dtype=np.int32),len(pattern)))
  lr.append((points@sub.T).ravel())
  lw.append(np.tile(hs,len(sets)))
 return np.concatenate(ls),np.concatenate(lr),np.concatenate(lw),groups

def solve(i,base,cap,output,mode):
 start=time.monotonic()
 hc=np.zeros(K,dtype=np.int16);hc[tm]=[(base>>z)&1 for z in range(len(tm))];zeta(hc)
 # Strengthen an induced-order bound by exactly one if the old subset's
 # (edge count, second and third degree moments) cannot occur in the
 # complete published maximum-order catalogue after deleting j vertices.
 mom2=np.zeros(K,dtype=np.int64);mom3=np.zeros(K,dtype=np.int64)
 ids=np.arange(K)
 for v in range(n):
  d=(hc-hc[ids&~(1<<v)]).astype(np.int64);mom2+=d*d;mom3+=d*d*d
 fp=fingerprint(hc,mom2,mom3)
 singles=cap1.copy();duos=cap2.copy();tightened={}
 for order in (range(7,18) if mode=="published-shapes" else ()):
  polls=[]
  for j,caps in ((1,singles),(2,duos)):
   if (order,j) not in FINGERPRINTS:continue
   known=FINGERPRINTS[order,j];masks=np.flatnonzero(size==order-j);miss=~np.isin(fp[masks],known)
   caps[masks[miss]]-=1;polls.append(int(np.count_nonzero(miss)))
  if polls:tightened[order]=polls
 r1=2*(singles-hc);r2=duos-hc
 bits=np.array([(base>>z)&1 for z in range(len(ts))],dtype=np.int8)
 localbounds=[]
 for tab,rs,hs,positions,pows in LOCAL_GROUPS:
  encoded=(bits[positions]@pows)[:,None]
  entries=tab[encoded,rs[None,:],hs[None,:]] if tab.ndim==3 else tab[encoded,hs[None,:]]
  localbounds.append(entries.ravel())
 LU=np.concatenate(localbounds) if localbounds else np.zeros(0,dtype=np.int16)
 @lru_cache(None)
 def make(key):
  typ,mask=key
  if typ==4:
   return np.r_[np.zeros(len(ps)),np.full(n,1 if mask==0 else -1)],15 if mask==0 else -10
  if typ==3:return np.r_[((pm&LS[mask])==pm),LW[mask]*((vm&LR[mask])==vm)],int(LU[mask])
  if typ==0:return np.r_[((pm&mask)==pm),np.zeros(n)],int(r1[mask])
  if typ==1:return np.r_[((pm&mask)==pm),((vm&mask)==vm)],int(r2[mask])
  row=np.zeros(w);a,b=ps[mask];row[mask]=row[len(ps)+a]=row[len(ps)+b]=1;return row,3
 basekeys=[(2,x) for x in range(len(ps))]+[(0,int(z)) for z in tm if r1[z]==4]
 basekeys+=[(4,0),(4,1),(0,K-1)]+[(1,int(v)) for v in np.flatnonzero(size==16)]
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
 result={'mode':mode,'node_limit':cap,'seconds':round(time.monotonic()-start,3),'row':i,'complete':unresolved==0,'unresolved':unresolved,'nodes':calls,'leaves':len(leaves),'maxdepth':depthMax}
 dest=output/f'row{i:04d}.json';part=dest.with_suffix('.tmp')
 part.write_text(json.dumps({'summary':result,'ex':ex,'base':str(base),'tightened_orders':list(tightened),'tree':tree,'leaves':leaves},separators=(',',':'))+'\n')
 os.replace(part,dest)
 make.cache_clear()
 return result

data=[int(s) for s in Path('published17masks.txt').read_text().splitlines()]
assert len(data)==2028 and hashlib.sha256(Path('published17masks.txt').read_bytes()).hexdigest()=='935c22a6eead9f9cca6005f0f07776b749cda76624d94378fb517b03faf745d8'
p=argparse.ArgumentParser()
p.add_argument('--shard',type=int,default=0);p.add_argument('--shards',type=int,default=1)
p.add_argument('--mode',choices=('cardinality','local','published-shapes'),default='local')
p.add_argument('--nodes',type=int,default=1200);p.add_argument('--rows',type=int,nargs='*')
p.add_argument('--out',type=Path,default=Path('order19-progress'))
args=p.parse_args()
if not __debug__:raise RuntimeError("Validation requires an ordinary Python invocation")
if args.mode=='cardinality':
 LS=np.zeros(0,dtype=np.int32);LR=LS;LW=LS;LOCAL_GROUPS=[]
else:
 LS,LR,LW,LOCAL_GROUPS=prepare_local()
FINGERPRINTS={(order,j):np.load(f'fingerprint-{order}-{j}.npy') for order in range(7,18) for j in (1,2)} if args.mode=='published-shapes' else {}
assert 0<=args.shard<args.shards
args.out.mkdir(parents=True,exist_ok=True)
ids=args.rows if args.rows is not None else range(args.shard,len(data),args.shards)
for i in ids:
 assert 0<=i<len(data)
 before=args.out/f'row{i:04d}.json'
 if before.exists():
  recorded=json.loads(before.read_bytes());assert int(recorded['base'])==data[i] and recorded['summary']['row']==i
  if recorded['summary']['complete']:continue
 print(json.dumps(solve(i,data[i],args.nodes,args.out,args.mode)),flush=True)
