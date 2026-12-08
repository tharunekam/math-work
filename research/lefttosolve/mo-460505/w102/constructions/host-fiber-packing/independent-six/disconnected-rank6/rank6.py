from disconnected import *
def inverse_det(M):
 M=M.copy(); n=len(M); I=np.eye(n,dtype=np.int16);det=1
 for j in range(n):
  p=next(i for i in range(j,n) if M[i,j])
  if p!=j:M[[j,p]]=M[[p,j]];I[[j,p]]=I[[p,j]];det=-det%3
  a=int(M[j,j]);det=det*a%3;M[j]=M[j]*a%3;I[j]=I[j]*a%3
  for i in range(n):
   if i==j:continue
   a=M[i,j];M[i]=(M[i]-a*M[j])%3;I[i]=(I[i]-a*I[j])%3
 return I,det

def good_pairs(C,F,H,marks):
 n=len(C);g=[0]*n
 secA=[{a:set(sec(a,y)) for a in A} for y in C]
 mem=[{e for e,h in H.items() if y in h} for y in C]
 for i,j in combinations(range(n),2):
  y,z=C[i],C[j]
  if F.intersection(sec(y,z)):continue
  common=mem[i]&mem[j]
  if any(len(marks[e]|{y,z})>4 for e in common):continue
  # A-secant collision across different A must come from a common pair host; all are now fixed.
  if any(secA[i][a]&secA[j][b] and tuple(sorted((A.index(a),A.index(b)))) not in common for a in A for b in A if a!=b):continue
  g[i]|=1<<j;g[j]|=1<<i
 return g

def run(p,G,model):
 K,own,H,marks=model;F=K|set().union(*marks.values());Hunion=set().union(*H.values());baseF=set(own)|Hunion
 f=next(f for f in P7 if not np.any(G@W[f]%3));keep=[j for j in range(7) if j!=next(i for i in range(7) if W[f,i])]
 M=G[np.ix_(keep,keep)];inv,det=inverse_det(M);assert np.array_equal(M@inv%3,np.eye(6,dtype=int))
 C=[y for y in ycand(*model) if W[y]@W[f]%3==0];X=W[C][:,keep];dp=X@inv@X.T%3;n=len(C)
 g=good_pairs(C,F,H,marks)
 # signed inner product graph (only after individually and pairwise physically compatible).
 mask=lambda ii:sum(1<<i for i in ii)
 support=mask(i for i in range(n) if dp[i,i]==(1-det)%3);axes=mask(i for i in range(n) if dp[i,i]==1)
 orth=[g[i]&mask(j for j in range(n) if dp[i,j]==0) for i in range(n)]
 prod=[[g[i]&mask(j for j in range(n) if dp[i,j]==v) for v in (0,1,2)] for i in range(n)]
 baseP=[p for p in P7 if p not in baseF and p not in F and all(not(set(sec(p,x))&(F|baseF)) for x in F)]
 counts=Counter();sets=[]
 def full(ys):
  counts['complete']+=1;Y=set(C[i] for i in ys);assert len(Y)==7;assert np.array_equal(W[list(Y)].T@W[list(Y)]%3,G)
  allpts=F|Y
  if not cap(allpts):return
  if any(len(allpts&h)>4 for h in H.values()):return
  counts['physical']+=1
  N=baseF|{q for y in Y for a in A for q in sec(a,y)}
  if allpts&set(own):return
  # All compulsory pair-host nonshorts are forbidden to anchor. baseF also contains shorts; safe for secant endpoints.
  pp=[p for p in baseP if p not in allpts|N and all(not(set(sec(p,x))&(allpts|N)) for x in allpts)]
  if pp:counts['anchored']+=1;counts['pairs']+=len(pp);sets.append((tuple(sorted(Y)),tuple(pp)))
 def axsearch(chosen,pool,k):
  if not k:full(chosen);return
  while pool.bit_count()>=k:
   b=pool&-pool;pool-=b;i=b.bit_length()-1;axsearch(chosen+[i],pool&orth[i],k-1)
 def search(chosen,pool,k,apos):
  if not k:
   counts['cliques']+=1;axsearch([i for i,s in chosen],apos,7-len(chosen));return
  while pool.bit_count()>=k:
   b=pool&-pool;pool-=b;i=b.bit_length()-1
   s=1 if not chosen else int((-det)*dp[chosen[0][0],i])%3
   if not s or any(s*t*int(dp[i,j])%3!=(-det)%3 for j,t in chosen):continue
   # Future signs determined by first support member; no unsafe pruning on sign.
   search(chosen+[(i,s)],pool&(prod[i][1]|prod[i][2]),k-1,apos&orth[i])
 for k in (4,5,7):
  if k%3==det:search([],support,k,axes)
 print('R6',p,det,n,len(baseP),*[counts[k] for k in ('cliques','complete','physical','anchored','pairs')],flush=True)
 return counts,sets
if __name__=='__main__':
 total=Counter();surv=[]
 for p,G,m in rows():
  if basis_rank(G)!=6:continue
  c,ys=run(p,G,m);total+=c
  if ys:surv.append((p,ys))
 print('TOTAL',dict(total),'rows',len(surv));import json;open('rank6-survivors.json','w').write(json.dumps(surv))
