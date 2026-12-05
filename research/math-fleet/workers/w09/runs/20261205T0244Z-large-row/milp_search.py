import numpy as np,sys,json,time
from scipy.sparse import csc_matrix
from scipy.optimize import milp,LinearConstraint,Bounds,linprog
m=json.load(open(sys.argv[1]));N=len(m['tail_labels']);K=m['chain_components'];A=m['tail_components'];B=m['head_components'];r=[];ri=[];ci=[]
for i,l in enumerate(open(sys.argv[2])):
 k,*v=map(int,l.split());es=list(zip(v[::2],v[1::2]));r.append(es);ri.extend([s for t,h in es for s in (t,N+h)]);ci.extend([i]*(2*k))
M=csc_matrix((np.ones(len(ri)),(ri,ci)),shape=(2*N,len(r)));rng=np.random.default_rng(829);print('rows',len(r),flush=True)
# LP-guided support plus random columns; the LP is only a heuristic guide.
c=rng.random(len(r));lp=linprog(c,A_eq=M,b_eq=np.ones(2*N),bounds=(0,1),method='highs',options={'time_limit':20});print('LP',lp.status,lp.message,flush=True)
if lp.x is not None:
 ids=np.union1d(np.flatnonzero(lp.x>1e-9),rng.choice(len(r),min(10000,len(r)),replace=False));print('subset',len(ids),'positive',sum(lp.x>1e-9),flush=True)
else:ids=rng.choice(len(r),min(15000,len(r)),replace=False)
for trial in range(2):
 t=time.monotonic();Q=M[:,ids];res=milp(np.zeros(len(ids)),integrality=np.ones(len(ids)),bounds=Bounds(0,1),constraints=LinearConstraint(Q,1,1),options={'time_limit':30});print('MILP',trial,res.status,res.message,'seconds',time.monotonic()-t,flush=True)
 if res.x is not None:
  chosen=ids[res.x>.5].tolist();cover=np.asarray(M[:,chosen].sum(axis=1)).ravel();assert np.all(cover==1);out={A[t]:B[h] for i in chosen for t,h in r[i]};cycles=[]
  for u in out:
   seen=[]
   while u in out and u not in seen:seen.append(u);u=out[u]
   if u in seen:cycles.append(sorted(seen[seen.index(u):]))
  print('exact degree cover',chosen,'cycles',sorted(set(tuple(s) for s in cycles)),flush=True);json.dump({'row_ids':chosen,'cycles':cycles},open('milp-candidate.json','w'));break
 ids=np.union1d(ids,rng.choice(len(r),min(10000,len(r)),replace=False))
