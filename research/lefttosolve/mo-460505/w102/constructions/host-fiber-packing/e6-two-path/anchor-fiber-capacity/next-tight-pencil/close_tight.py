# Exact contained residual host census for the ten next all-A tight pencils.
import json,itertools,numpy as np
from functools import lru_cache
from collections import Counter
N=2187; pw=3**np.arange(7); D=(np.arange(N)[:,None]//pw)%3
neg=(-D%3)@pw; j=np.argmax(D!=0,axis=1); C=np.where(D[np.arange(N),j]==2,neg,np.arange(N))
P=list(map(int,np.flatnonzero((C==np.arange(N))&(np.arange(N)>0)))); A=[1,3,9,27,81]
@lru_cache(None)
def sec(a,b):return frozenset(map(int,C[((D[a]+np.array([D[b],-D[b]]))%3)@pw]))
def span(S):
 v=np.zeros((1,7),dtype=int)
 for x in S:v=np.unique(np.concatenate([v,(v+D[x])%3,(v-D[x])%3]),axis=0)
 return frozenset(map(int,C[v@pw]))-{0}
def ends(t):return set.union(*(set(sec(a,t)) for a in A if a!=t))
def cap(S):return all(not(sec(a,b)&S) for a,b in itertools.combinations(sorted(S),2))
def bset(S):return sum(1<<int(x) for x in set(S))
rows=json.load(open('four-classes.json'))
cases=[(0,601),(0,637),(1,601),(1,637),(2,588),(2,628),(2,670),(3,588),(3,628),(3,670)]
for r,p in cases:
 L,Y,K,hs=rows[r]; K=set(K); L=set(L);Y=set(Y);AA=set(A); H0=[(span(S),set(S)) for S in hs];F=set.union(*(set(h-s) for h,s in H0),*(ends(x) for x in K));kb=K|{p};pe=set.union(*(set(sec(p,x)) for x in K));assert len(pe)==40 and not pe&(K|F)
 E={}; PP={}
 for t in P:
  if t in kb|F|pe or not cap(K|{t}):continue
  e=ends(t); pp=set(sec(p,t))
  if len(e)!=10 or e&(kb|F|pe) or pp&(K|F|e):continue
  if D[t,6]:continue # fixed hyperplane form 729
  E[t]=e;PP[t]=pp
 T=sorted(E);assert len(T) in (11,14),(r,p,len(T))
 H={x for x in P if not D[x,6]};assert p in H
 def q(x):return min(x,*sec(p,x))
 # q only called on non-p points; min of three projective points in the p-fibre.
 qmap={x:q(x) for x in H if x!=p}
 def proj(S):return bset(qmap[x] for x in S if x in H)
 fb=proj(F); assert fb.bit_count() in (71,72)
 eproj={t:proj(E[t]) for t in T}
 inside=K&H; W=12+4*len(AA&H)+len(L&H)+2*len(Y&H)+3*len((K-AA-L-Y)&H);assert (W-24)%3==0
 fixedn=sum(h<=H for h,s in H0)
 # t compatibility includes exact cap and compulsory nonshort ownership.
 pairbad=set()
 for t,u in itertools.combinations(T,2):
  if E[t]&E[u] or E[t]&{u} or E[u]&{t} or PP[t]&(PP[u]|E[u]|{u}) or PP[u]&(E[t]|{t}) or not cap(kb|{t,u}):pairbad.add((t,u))
 # Enumerate every possible new contained residual host roster, before choosing the inside T set.
 cand=[]
 for S0 in itertools.combinations(sorted(inside|set(T)),4):
  S=set(S0); a=S&AA
  if len(a)>1 or (not a and S&L) or not cap(S):continue
  h=span(S)
  if len(h)!=13 or not h<=H or h&K!=S&K or p in h or h&pe:continue
  if any(len(h&g)>1 or not(h&g)<=S&ss for g,ss in H0):continue
  if any(sec(a,x)&h and not {a,x}<=S for a in A for x in K-{a}):continue
  if any(sec(a,x)&h and not {a,x}<=S for a in A for x in (S&set(T))-{a}):continue
  non=h-S; fp=proj(non)
  if (fb|fp).bit_count()>84:continue
  bad=0; need=0
  for i,t in enumerate(T):
   if t in S:need|=1<<i
   if t in h-S or PP[t]&h or any(sec(a,t)&h and not {a,t}<=S for a in A):bad|=1<<i
  if need&bad:continue
  cand.append((S0,h,S,need,bad,fp))
 stats=Counter(); maxn=0; maxleft=0; examples=[]
 for mask in range(1<<len(T)):
  ts={t for i,t in enumerate(T) if mask>>i&1};n=len(ts)
  if any(t in ts and u in ts for t,u in pairbad) or not cap(kb|ts):stats['cap/ownership']+=1;continue
  f=fb
  for t in ts:f|=eproj[t]
  if f.bit_count()>84:stats['fibre']+=1;continue
  # All 17 new T; inside count n. Exact upper bound on anchor hosts.
  c=(W-24)//3+n;amax=(84-f.bit_count())//3; req=max(0,c-amax-fixedn)
  # Every A has 8 single-A hosts, containing 24 neighbors after its four pair hosts.
  # Each noncontained one contributes at most one other positive in H, so contained lower bound.
  ca=[]
  for a in A:
   fixedneigh=set.union(*(ss-{a} for g,ss in H0 if a in ss)); assert len(fixedneigh)==12
   na=len((inside|ts)-{a}-fixedneigh)
   ca.append(max(0,(na-7)//2))
  req=max(req,sum(ca));good=[]
  for i,(S0,h,S,need,bad,fp) in enumerate(cand):
   if need&~mask or bad&mask or (fp|f).bit_count()>84:continue
   good.append(i)
  stats['eligible subsets']+=1;maxn=max(maxn,len(good))
  if len(good)<req or any(sum(a in cand[i][2] for i in good)<ca[j] for j,a in enumerate(A)):
   stats['host capacity']+=1;continue
  # Pairwise host compatibility and total projected forbidden budget; allow at most one copy of plane.
  adj={i:{j for j in good if j>i and len(cand[i][1]&cand[j][1])<=1 and (cand[i][1]&cand[j][1])<=cand[i][2]&cand[j][2]} for i in good}
  def dfs(av,chosen,ff,counts):
   if len(chosen)>=req and all(x>=y for x,y in zip(counts,ca)):return True
   if len(chosen)+len(av)<req:return False
   if any(counts[j]+sum(a in cand[i][2] for i in av)<ca[j] for j,a in enumerate(A)):return False
   for i in sorted(av):
    g=ff|cand[i][5]
    if g.bit_count()>84:continue
    cc=[x+(a in cand[i][2]) for x,a in zip(counts,A)]
    if dfs(av&adj[i],chosen+[i],g,cc):return True
   return False
  if not dfs(set(good),[],f,[0]*5):stats['packing']+=1;continue
  stats['survive']+=1;maxleft=max(maxleft,n)
  examples.append((mask,n,req,len(good)))
 print(r,p,len(T),len(cand),dict(stats),maxn,maxleft,examples[:10],flush=True)
