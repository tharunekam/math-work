from rank6 import *
import json
# Nondegenerate 2D kernel of determinant 1, and cap implies minimum weight 4.
# The two possible column-multiplicity patterns, up to orthogonal changes of basis.
TEMPLATES=[[(1,1),(1,2),(1,0),(1,0),(0,1),(0,1),(0,0)],[(1,1),(1,1),(1,2),(1,2),(1,0),(1,0),(1,0)]]
def run5(p,G,m):
 K,own,H,marks=m;F=K|set().union(*marks.values());baseF=set(own)|set().union(*H.values())
 keep=next(k for k in combinations(range(7),5) if basis_rank(G[np.ix_(k,k)])==5);inv,det=inverse_det(G[np.ix_(keep,keep)]);assert det==1
 fs=[f for f in P7 if not np.any(G@W[f]%3)];assert len(fs)==4
 C=[y for y in ycand(*m) if all(W[y]@W[f]%3==0 for f in fs)];X=W[C][:,keep];dp=X@inv@X.T%3;n=len(C);g=good_pairs(C,F,H,marks)
 baseP=[p for p in P7 if p not in baseF and p not in F and all(not(set(sec(p,x))&(F|baseF)) for x in F)]
 norm=[int(dp[i,i]) for i in range(n)];done=set();counts=Counter();ret=[]
 def full(ys):
  Y=tuple(sorted(C[i] for i,s in ys));counts['template_hits']+=1
  if Y in done:return
  done.add(Y);assert np.array_equal(W[list(Y)].T@W[list(Y)]%3,G);counts['complete']+=1
  allpts=F|set(Y)
  if not cap(allpts) or any(len(allpts&h)>4 for h in H.values()) or allpts&set(own):return
  counts['physical']+=1
  N=baseF|{q for y in Y for a in A for q in sec(a,y)}
  pp=[p for p in baseP if p not in allpts|N and all(not(set(sec(p,x))&(allpts|N)) for x in allpts)]
  if pp:counts['anchored']+=1;counts['pairs']+=len(pp);ret.append((Y,pp))
 for T in TEMPLATES:
  assert np.array_equal(np.array(T).T@np.array(T)%3,np.eye(2,dtype=int))
  def dfs(chosen):
   k=len(chosen)
   if k==7:full(chosen);return
   r=T[k];want=(1-sum(x*x for x in r))%3
   for i in range(n):
    if norm[i]!=want or any(i==j or not(g[i]>>j&1) for j,s in chosen):continue
    if k and T[k-1]==r and i<=chosen[-1][0]:continue
    for s in (1,2) if k else (1,):
     if any((s*t*int(dp[i,j])+sum(x*y for x,y in zip(r,T[l])))%3 for l,(j,t) in enumerate(chosen)):continue
     dfs(chosen+[(i,s)])
  dfs([])
 print('R5',p,n,len(baseP),*[counts[k] for k in ('template_hits','complete','physical','anchored','pairs')],flush=True)
 return counts,ret
if __name__=='__main__':
 total=Counter();surv=[]
 for p,G,m in rows():
  if basis_rank(G)!=5:continue
  c,ys=run5(p,G,m);total+=c
  if ys:surv.append((p,ys))
 print('TOTAL',dict(total),'rows',len(surv));open('rank5-survivors.json','w').write(json.dumps(surv))
