import itertools,json,sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def verify(r):
 p,d=r['p'],r['delta']; matrices=[m for m in itertools.product(range(p),repeat=4) if (m[0]*m[3]-m[1]*m[2])%p==d]; idx={m:i for i,m in enumerate(matrices)}; N=len(matrices)
 marks=[(1,0,0,1),(0,-1,1,0),(1,1,0,1),(1,-1,0,1)]
 def prod(x,y): return tuple(sum(x[2*i+k]*y[2*k+j] for k in range(2))%p for i in range(2) for j in range(2))
 E=np.array([[idx[prod(x,m)] for m in marks] for x in matrices],np.int32)
 tr=np.array([(a+d)%p for a,b,c,d in matrices]); buckets=[np.flatnonzero(tr==t) for t in range(p)]
 reaches=[]
 for b in buckets:
  v=0
  for t in np.unique(E[b]):v|=1<<int(t)
  reaches.append(v)
 def check(D):
  X=np.concatenate([buckets[t] for t in D]); L=2*len(X); u=0
  for t in D:u|=reaches[t]
  if u.bit_count()<L:return 0
  Z=np.repeat(E[X],2,axis=0); A=csr_matrix((np.ones(4*L,dtype=np.int8),Z.ravel(),np.arange(0,4*L+1,4,dtype=np.int32)),shape=(L,N)); mate=maximum_bipartite_matching(A,perm_type='column'); ok=bool(np.all(mate>=0))
  if ok:assert len(set(mate.tolist()))==L and np.all(np.any(Z==mate[:,None],axis=1))
  return 2 if ok else 1
 W=r['witness']; assert check(W)==2 and sum(len(buckets[t]) for t in W)==r['max_volume_at_max_cardinality']
 # Every larger cardinality, and each same-size region exceeding the volume, must fail.
 # Negation maps matrices to their negatives and commutes with all four marks.
 total=hall=match=0; K=r['max_cardinality']; V=r['max_volume_at_max_cardinality']
 for k in range(p,K-1,-1):
  for D in itertools.combinations(range(p),k):
   if k==K and sum(len(buckets[t]) for t in D)<=V:continue
   if D>tuple(sorted((-x)%p for x in D)):continue
   total+=1; v=check(D); assert v<2,(D,v)
   if v:match+=1
   else:hall+=1
 print(json.dumps(dict(p=p,delta=d,verified_witness_targets=2*V,upper_bound_cases=total,hall_reject=hall,matching_reject=match)),flush=True)
if __name__=='__main__':
 for f in sys.argv[1:]:verify(json.load(open(f)))
