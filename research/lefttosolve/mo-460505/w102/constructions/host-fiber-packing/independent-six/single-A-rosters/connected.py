from rank6 import *
import json

def connected_rows():
 for s,n in reps:
  if len(list(components(s)))!=1:continue
  for R,roots,owners in assignments(s):
   if roots is not None:continue
   v=V[list(R.values())]
   if any(nz[0]!=1 for j in range(6) if len(nz:=v[:,j][v[:,j]!=0])):continue
   L={i:int(canon[plus[N,r]]) for i,r in R.items()}
   m=model(L,owners)
   if m is None:continue
   X=W[list(m[0])];G=X.T@X%3
   if basis_rank(G)==6:yield s,G,m,L

def connected_factors(G,m):
 K,own,H,marks=m;F=K|set().union(*marks.values());baseF=set(own)|set().union(*H.values());
 f=next(f for f in P7 if not np.any(G@W[f]%3));keep=[j for j in range(7) if j!=next(i for i in range(7) if W[f,i])]
 M=G[np.ix_(keep,keep)];inv,det=inverse_det(M);assert det==2
 C=[]
 for p in P7:
  if p in K or p in own or W[p]@W[f]%3:continue
  if any(F.intersection(sec(p,x)) for x in F if x!=p):continue
  if any(p in h and len(marks[e]|{p})>4 for e,h in H.items()):continue
  ok=True
  for i,a in enumerate(A):
   expect=next((e for e,h in H.items() if p in h and a in h),None)
   for x in sec(a,p):
    if x in F or any(x in h and e!=expect for e,h in H.items()):ok=False;break
    if x in own and own[x]!=expect and (expect is not None or i not in own[x]):ok=False;break
   if not ok:break
  if ok:C.append(p)
 X=W[C][:,keep];dp=X@inv@X.T%3;n=len(C);g=[0]*n
 sa=[[set(sec(a,p)) for a in A] for p in C];mh=[{e for e,h in H.items() if p in h} for p in C]
 for i,j in combinations(range(n),2):
  p,q=C[i],C[j]
  if F.intersection(sec(p,q)):continue
  common=mh[i]&mh[j]
  if any(len(marks[e]|{p,q})>4 for e in common):continue
  pairs={tuple(sorted((a,b))) for a in range(6) for b in range(6) if a!=b and sa[i][a]&sa[j][b]}
  if len(common|pairs)>1:continue
  ok=True
  for e in pairs:
   a,b=map(A.__getitem__,e);h=plane(a,b,p)
   if q not in h or len((h&F)|{p,q})>4 or any(len(h&z)>1 for ee,z in H.items() if ee!=e) or any(own.get(x,e)!=e for x in h):ok=False;break
  if ok:g[i]|=1<<j;g[j]|=1<<i
 mask=lambda x:sum(1<<i for i in x);support=mask(i for i in range(n) if dp[i,i]==2);axes=mask(i for i in range(n) if dp[i,i]==1)
 orth=[g[i]&mask(j for j in range(n) if dp[i,j]==0) for i in range(n)];nonorth=[g[i]&mask(j for j in range(n) if dp[i,j]) for i in range(n)]
 bp=[p for p in P7 if p not in F|baseF and all(not(set(sec(p,x))&(F|baseF)) for x in F)]
 rows=[];ct=Counter()
 def full(chosen):
  Y={C[i] for i in chosen};assert len(Y)==7 and np.array_equal(W[list(Y)].T@W[list(Y)]%3,G)
  ct['complete']+=1;K2=F|Y
  if not cap(K2) or K2&set(own):return
  ct['physical']+=1
  R=baseF|{q for y in Y for a in A for q in sec(a,y)}
  pp=[p for p in bp if p not in K2|R and all(not(set(sec(p,x))&(K2|R)) for x in K2)]
  if pp:ct['sets']+=1;ct['pairs']+=len(pp);rows.append((sorted(Y),pp))
 def ax(chosen,pool,k):
  if not k:full(chosen);return
  while pool.bit_count()>=k:
   b=pool&-pool;pool-=b;i=b.bit_length()-1;ax(chosen+[i],pool&orth[i],k-1)
 def sup(chosen,pool,k,apos):
  if not k:ct['cliques']+=1;ax([i for i,s in chosen],apos,2);return
  while pool.bit_count()>=k:
   b=pool&-pool;pool-=b;i=b.bit_length()-1;s=1 if not chosen else int(dp[chosen[0][0],i])
   if not s or any(s*t*int(dp[i,j])%3!=1 for j,t in chosen):continue
   sup(chosen+[(i,s)],pool&nonorth[i],k-1,apos&orth[i])
 sup([],support,5,axes);return rows,ct
if __name__=='__main__':
 out=[];ct=Counter()
 for s,G,m,L in connected_rows():
  rows,c=connected_factors(G,m);ct+=c;out.append({'matchings':s,'L':L,'factors':rows});print('ROW',s,L,dict(c),flush=True)
 print('TOTAL',dict(ct));open('connected.json','w').write(json.dumps(out))
