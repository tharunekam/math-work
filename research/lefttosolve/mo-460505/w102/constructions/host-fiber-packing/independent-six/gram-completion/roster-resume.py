from itertools import combinations, permutations, product
from collections import Counter
import os
seen_cases=[0]
SKIP=int(os.environ.get("W102_SKIP","0"))
import numpy as np
# coordinates in F3^6; a seventh coordinate is handled separately.
N=729
V=np.array([[(i//3**j)%3 for j in range(6)] for i in range(N)],dtype=np.int16)
P=3**np.arange(6,dtype=np.int16)
add=((V[:,None,:]+V[None,:,:])%3)@P
neg=(-V%3)@P
A=[3**j for j in range(6)]
D={e:set(int(add[a,b]) for a in (A[e[0]],neg[A[e[0]]]) for b in (A[e[1]],neg[A[e[1]]])) for e in combinations(range(6),2)}
def match(v):
 if not v: yield ();return
 a,*w=v
 for b in w:
  for m in match([x for x in w if x!=b]):yield tuple(sorted(((a,b),)+m))
M=list(match(list(range(6))))
perms=[tuple(M.index(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in m))) for m in M) for p in permutations(range(6))]
sets=set(combinations(range(15),7)); reps=[]
while sets:
 s=min(sets); orbit={tuple(sorted(p[i] for i in s)) for p in perms};sets-=orbit
 c=Counter(e for i in s for e in M[i]);
 if max(c.values())<=2:reps.append((s,len(orbit)))
print('reps',len(reps),'labelled',sum(n for _,n in reps),flush=True)
# Use oriented tree representatives r_i=r+delta_i. Every non-tree constraint
# allows either difference in D or sum in D. In the latter case 2r+delta_i+delta_j in D.
def assignments(S):
 labels=sorted(set(e for i in S for e in M[i]));owners={e:[i for i in S if e in M[i]] for e in labels}
 edges=[(ij[0],ij[1],e) for e,ij in owners.items() if len(ij)==2]
 tree=[];seen={S[0]}
 while len(seen)<len(S):
  for a,b,e in edges:
   if (a in seen)!=(b in seen):
    if b in seen:a,b=b,a
    tree.append((a,b,e));seen.add(b);break
  else:raise AssertionError('disconnected')
 for ds in product(*(sorted(D[e]) for a,b,e in tree)):
  R={S[0]:0}
  for (a,b,e),d in zip(tree,ds):R[b]=int(add[R[a],d])
  roots=None
  for a,b,e in edges:
   if int(add[R[a],neg[R[b]]]) in D[e]:continue
   # 2r = d-delta_a-delta_b, so r=-(d-delta_a-delta_b)
   s=int(add[R[a],R[b]]);possible={int(add[s,neg[d]]) for d in D[e]}
   roots=possible if roots is None else roots&possible
   if not roots:break
  if roots is None or roots:yield R,roots,owners

def components(S):
 left=set(S)
 while left:
  group={min(left)}
  while True:
   nxt=group|{i for i in left if any(set(M[i])&set(M[j]) for j in group)}
   if nxt==group:break
   group=nxt
  left-=group;yield tuple(sorted(group))
for s,n in reps:
 g=max(components(s),key=len)
 ct=Counter()
 for R,roots,owners in assignments(g):
  ct['free' if roots is None else 'fixed']+=1
  ct['roots']+=0 if roots is None else len(roots)
 print('zero-triple',s,n,g,dict(ct),flush=True)
# One triple forces all six bipartite matchings on the remaining L.
g=tuple(i for i,m in enumerate(M) if all(a<3<=b for a,b in m))
ct=Counter()
for R,roots,owners in assignments(g):
 ct['free' if roots is None else 'fixed']+=1;ct['roots']+=0 if roots is None else len(roots)
print('one-triple',g,dict(ct),flush=True)
# Independent physical checks using signed-coordinate symmetry and literal point sets.
N7=2187
W=np.array([[(i//3**j)%3 for j in range(7)] for i in range(N7)],dtype=np.int16)
Q=3**np.arange(7,dtype=np.int16)
plus=((W[:,None,:]+W[None,:,:])%3)@Q
minus=(-W%3)@Q
canon=np.minimum(np.arange(N7),minus)
from functools import lru_cache
@lru_cache(None)
def plane(a,b,c):
 return frozenset(int(canon[plus[plus[x,y],z]]) for x in (0,a,minus[a]) for y in (0,b,minus[b]) for z in (0,c,minus[c]))-{0}
def sec(a,b):return (int(canon[plus[a,b]]),int(canon[plus[a,minus[b]]]))
def physical(S):
 ct=Counter();labels=sorted(set(e for i in S for e in M[i]));
 for R,roots,owners in assignments(S):
  # All coordinate sign changes act on deltas; choose canonical first nonzero entry.
  delta=np.array(list(R.values()));v=V[delta];used=0;good=True
  for j in range(6):
   q=v[:,j];nz=q[q!=0]
   if len(nz):
    used+=1
    if nz[0]!=1:good=False;break
  if not good:continue
  weight=2**used
  rr=list(range(N))+[N] if roots is None else sorted(roots)
  for root in rr:
   ext=root==N;key='ext' if ext else 'int';ct[key+'_rel']+=weight
   L={i:int(canon[plus[root,r]]) for i,r in R.items()};known=set(A)|set(L.values())
   if 0 in known or len(known)!=6+len(S) or any(known.intersection(sec(a,b)) for a,b in combinations(known,2)):continue
   ct[key+'_cap']+=weight
   ownership={};ok=True
   for e in D:
    a,b=map(A.__getitem__,e);pts=[a,b]+[L[i] for i in owners.get(e,[])]
    for u,v in combinations(pts,2):
     for p in sec(u,v):
      if p in ownership and ownership[p]!=e:ok=False
      ownership[p]=e
   if not ok:continue
   ct[key+'_sec']+=weight
   hosts={};marks={}
   for e in labels:
    a,b=map(A.__getitem__,e);ls=[L[i] for i in owners[e]];h=plane(a,b,ls[0]);m=set([a,b]+ls)
    if len(h)!=13 or h&known!=m or any(ownership.get(p,e)!=e for p in h):ok=False;break
    hosts[e]=h;marks[e]=m
   if not ok:continue
   for e,f in combinations(labels,2):
    x=hosts[e]&hosts[f]
    if len(x)>1:ok=False;break
    marks[e]|=x;marks[f]|=x
   if not ok or any(len(m)>4 or any(m.intersection(sec(a,b)) for a,b in combinations(m,2)) for m in marks.values()):continue
   ct[key+'_host']+=weight
   if ext and len(S)==7:
    matrix=np.vstack((W[A],W[list(L.values())])); gram=(matrix.T@matrix)%3; G=gram.copy(); rank=0;det=1
    for j in range(7):
     piv=next((i for i in range(rank,7) if G[i,j]),None)
     if piv is None:continue
     if piv!=rank:G[[piv,rank]]=G[[rank,piv]];det=-det%3
     a=int(G[rank,j]);det=det*a%3;G[rank]=G[rank]*a%3
     for i in range(rank+1,7):G[i]=(G[i]-G[i,j]*G[rank])%3
     rank+=1
    ct['gram_'+str(rank)+'_'+str(det if rank==7 else 0)]+=weight
   if ext and len(S)==7 and rank==6:
    forced=known|set().union(*marks.values())
    # Compute the kernel using every projective vector (independent of row reduction).
    projective=[p for p in range(1,N7) if canon[p]==p]
    fs=[p for p in projective if not np.any(gram@W[p]%3)]
    assert len(fs)==1
    f=fs[0]; keep=[j for j in range(7) if j!=next(i for i in range(7) if W[f,i])]
    small=gram[np.ix_(keep,keep)]
    # Direct modular inverse by searching the 729 possible column vectors.
    inv=np.empty((6,6),dtype=np.int16)
    images=V@small.T%3
    for j in range(6):
     target=np.eye(6,dtype=np.int16)[j];solutions=np.where(np.all(images==target,axis=1))[0];assert len(solutions)==1;inv[:,j]=V[solutions[0]]
    # Determinant independently via Leibniz formula.
    det=0
    for p in permutations(range(6)):
     sgn=(-1)**sum(p[i]>p[j] for i in range(6) for j in range(i+1,6))
     det+=sgn*int(np.prod([small[i,p[i]] for i in range(6)]))
    det%=3;assert det in (1,2)
    cand=[]
    for p in projective:
     if p in known or p in ownership or int(W[p]@W[f])%3:continue
     if any(forced.intersection(sec(p,x)) for x in forced if x!=p):continue
     if any(p in hosts[e] and p not in marks[e] and len(marks[e])==4 for e in hosts):continue
     ok=True
     for i,a in enumerate(A):
      expect=next((e for e,h in hosts.items() if p in h and a in h),None)
      for x in sec(a,p):
       if x in forced or any(x in h and e!=expect for e,h in hosts.items()):ok=False;break
       if x in ownership and ownership[x]!=expect and (expect is not None or i not in ownership[x]):ok=False;break
      if not ok:break
     if ok:cand.append(p)
    X=W[cand][:,keep];dp=X@inv@X.T%3;n=len(cand)
    # Pair compatibility checked through explicit set intersections of A-y secants.
    good=[set() for _ in cand]
    sec_by=[{a:set(sec(A[a],p)) for a in range(6)} for p in cand]
    for i,j in combinations(range(n),2):
     p,q=cand[i],cand[j]
     if forced.intersection(sec(p,q)):continue
     common=[e for e,h in hosts.items() if p in h and q in h]
     if any(len(marks[e]|{p,q})>4 for e in common):continue
     pairs={tuple(sorted((a,b))) for a in range(6) for b in range(6) if a!=b and sec_by[i][a]&sec_by[j][b]}
     labels2=set(common)|pairs
     if len(labels2)>1:continue
     ok=True
     for e in pairs:
      a,b=map(A.__getitem__,e);h=plane(a,b,p)
      if q not in h or len((h&forced)|{p,q})>4 or any(len(h&g)>1 for f,g in hosts.items() if f!=e) or any(ownership.get(x,e)!=e for x in h):ok=False;break
     if not ok:continue
     good[i].add(j);good[j].add(i)
    support=[i for i in range(n) if dp[i,i]==(1-det)%3]
    axes={i for i in range(n) if dp[i,i]==1}
    baseF=set(ownership)|set().union(*hosts.values())
    baseP=[p for p in projective if p not in baseF and p not in forced and all(not (set(sec(p,x))&(forced|baseF)) for x in forced)]
    counts=Counter()
    def full(chosen,axis):
     counts['complete']+=1
     ys=[cand[i] for i,s in chosen]+[cand[i] for i in axis];assert len(ys)==7
     assert np.array_equal(W[ys].T@W[ys]%3,gram)
     allpts=forced|set(ys);F=baseF|{x for y in ys for a in A for x in sec(a,y)}
     if any(allpts.intersection(sec(y,x)) for y in ys for x in allpts if x!=y):return
     if allpts.intersection(ownership):return
     counts['fullcap']+=1
     pp=[p for p in baseP if p not in allpts and p not in F and all(not (set(sec(p,x))&(allpts|F)) for x in allpts)]
     if pp:counts['anchorRows']+=1;counts['anchorPairs']+=len(pp)
     # Independent complete pair-A roster relaxation. All geometry is explicit sets;
     # the finite free packing search uses Python arbitrary precision masks.
     K=allpts;need=37-len(K)
     if need<0 or any(K.intersection(sec(a,b)) for a,b in combinations(K,2)):return
     mh={e:marks[e]|(h&K) for e,h in hosts.items()}
     if any(len(s)>4 for s in mh.values()):return
     ownpos={}
     for a in A:
      for x in K-{a}:
       for q in sec(a,x):ownpos.setdefault(q,set()).add((a,x))
     endpoints=set(ownpos)
     if endpoints&K:return
     @lru_cache(None)
     def pairhost(a,b,x,y):
      if a==b or x in A or y in A:return False
      e=tuple(sorted((A.index(a),A.index(b))));h=plane(a,b,x)
      return (y in h and len((h&K)|{x,y})<=4 and
        all(len(h&g)<=1 if f!=e else h==g for f,g in hosts.items()) and
        all(ownership.get(v,e)==e for v in h))
     def bitset(s):return sum(1<<x for x in s)
     def indices(mask):
      while mask:
       b=mask&-mask;yield b.bit_length()-1;mask^=b
     for p in pp:
      P0={v for x in K for v in sec(p,x)}
      if P0&(F|endpoints):continue
      seen_cases[0]+=1
      if seen_cases[0]<=SKIP:continue
      knownP=K|{p};dom=[];ae=[];pe=[];pairends=[]
      for t in projective:
       if t in knownP or t in P0 or t in endpoints or t in ownership:continue
       if any(knownP.intersection(sec(t,x)) for x in knownP):continue
       if any(t in h and len(mh[e])==4 for e,h in hosts.items()):continue
       P=set(sec(p,t))
       if P&(F|endpoints|knownP):continue
       E0=set();se=[];ok=True
       for a in A:
        lab=next((e for e,h in hosts.items() if a in h and t in h),None);ends=set(sec(a,t));se.append(ends)
        if ends&(P0|knownP|P):ok=False;break
        for q in ends:
         if any(q in h and e!=lab for e,h in hosts.items()) or any(not pairhost(a,b,t,x) for b,x in ownpos.get(q,())):ok=False;break
        if not ok:break
        E0|=ends
       if ok:dom.append(t);ae.append(E0);pe.append(P);pairends.append(se)
      d=len(dom);idx={t:i for i,t in enumerate(dom)};fp=[{t}|a|b for t,a,b in zip(dom,ae,pe)];assert all(len(x)==15 for x in fp)
      @lru_cache(None)
      def goodpair(i,j):
       if i==j:return False
       t,u=dom[i],dom[j]
       if knownP.intersection(sec(t,u)) or u in ae[i]|pe[i] or t in ae[j]|pe[j] or (pe[i]&(ae[j]|pe[j])) or pe[j]&ae[i]:return False
       if any(t in h and u in h and len(mh[e])+2>4 for e,h in hosts.items()):return False
       labels2=set()
       if ae[i]&ae[j]:
        for a in range(6):
         for b in range(6):
          if not pairends[i][a]&pairends[j][b]:continue
          if a==b or not pairhost(A[a],A[b],t,u):return False
          labels2.add(tuple(sorted((a,b))))
       return len(labels2)<=1
      ro={};allcand=K|set(dom)
      for e in D:
       a,b=map(A.__getitem__,e);fixed=e in hosts
       planes={hosts[e]} if fixed else {plane(a,b,x) for x in allcand-set(A)}
       rr=[]
       for h in planes:
        if len(h)!=13 or p in h or h&P0:continue
        kh=h&K
        if len(kh)>4 or (h&set(A))!={a,b} or (not fixed and h&set(L.values())):continue
        if any(len(h&g)>1 for f,g in hosts.items() if f!=e) or any(ownership.get(v,e)!=e for v in h):continue
        for x,y in combinations(sorted((h&allcand)-{a,b}),2):
         q={a,b,x,y}
         if len(q)!=4 or not kh<=q or any(q.intersection(sec(s,t)) for s,t in combinations(q,2)):continue
         if any(not ({u,w}<=q) for v in h for u,w in ownpos.get(v,())):continue
         required={idx[z] for z in q if z in idx};forbidden=set();ok=True
         for i,z in enumerate(dom):
          if i in required:
           if h&pe[i] or any(A[k] not in q and h&pairends[i][k] for k in range(6)):ok=False;break
          elif z in h or h&ae[i] or h&pe[i]:forbidden.add(i)
         if not ok or any(not goodpair(i,j) for i,j in combinations(required,2)):continue
         rr.append((h,q,bitset(required),bitset(forbidden)))
       ro[e]=rr
      minro=min(map(len,ro.values()));totalro=sum(map(len,ro.values()));outcome=False
      if minro:
       # Build adjacency on demand, independently of the C++ branch ordering.
       adj=[0]*d;packadj=[0]*d;fpbits=[bitset(q) for q in fp]
       for i,j in combinations(range(d),2):
        if not goodpair(i,j):continue
        adj[i]|=1<<j;adj[j]|=1<<i
        if not fpbits[i]&fpbits[j]:packadj[i]|=1<<j;packadj[j]|=1<<i
       labelorder=sorted(ro,key=lambda e:len(ro[e]));allmask=(1<<d)-1
       def packing(pool,k,shorts):
        if not k:return True
        if pool.bit_count()<k:return False
        union=0
        for i in indices(pool):union|=fpbits[i]
        if union.bit_count()<15*k:return False
        # Independent coloring: partition into nonadjacent sets by maximal first-fit.
        color=[];order=[];un=pool;c=0
        while un:
         c+=1;avail=un
         while avail:
          i=(avail&-avail).bit_length()-1;order.append(i);color.append(c)
          un^=1<<i;avail&=~((1<<i)|packadj[i])
        for i,c in zip(reversed(order),reversed(color)):
         if c<k:return False
         t=dom[i]
         if all(not shorts.intersection(sec(t,x)) for x in shorts):
          nextpool=pool&packadj[i]
          for x in shorts:
           for v in sec(t,x):
            if v in idx:nextpool&=~(1<<idx[v])
          if packing(nextpool,k-1,shorts|{t}):return True
         pool&=~(1<<i)
        return False
       def rostersearch(pos,req,forb,chosen):
        if req.bit_count()>need or req&forb:return False
        if pos==len(labelorder):
         short=set(knownP);available=allmask&~(req|forb)
         for i in indices(req):
          t=dom[i]
          if any(short.intersection(sec(t,x)) for x in short):return False
          short.add(t);available&=adj[i]
         for i in list(indices(available)):
          if any(short.intersection(sec(dom[i],x)) for x in short):available&=~(1<<i)
         return packing(available,need-req.bit_count(),short)
        for h,q,r,f in ro[labelorder[pos]]:
         if (r&forb) or (f&req):continue
         if any(len(h&g)>1 or not (h&g)<=q&s for g,s in chosen):continue
         rq=req|r
         if any((rq&~adj[i])&~(1<<i) for i in indices(r)):continue
         if rostersearch(pos+1,rq,forb|f,chosen+[(h,q)]):return True
        return False
       outcome=rostersearch(0,0,0,[])
      print('ROSTER',tuple(S),need,d,minro,totalro,int(outcome),flush=True)

    def axsearch(chosen,pool,k,axis):
     if not k:full(chosen,axis);return
     for i in sorted(pool):axsearch(chosen,{j for j in pool&good[i] if j>i and dp[i,j]==0},k-1,axis+[i])
    def search(chosen,pool,k):
     if not k:
      counts['cliques']+=1
      axsearch(chosen,{i for i in axes if all(i in good[j] and dp[i,j]==0 for j,s in chosen)},7-len(chosen),[]);return
     if len(pool)<k:return
     for t,i in enumerate(pool):
      sign=1 if not chosen else int(-det*dp[chosen[0][0],i])%3
      if not sign or any(sign*s*int(dp[i,j])%3!=(-det)%3 or j not in good[i] for j,s in chosen):continue
      search(chosen+[(i,sign)],[j for j in pool[t+1:] if j in good[i] and dp[i,j]],k-1)
    for k in (4,5,7):
     if k%3==det:search([],support,k)
    print('FULL',tuple(S),weight,len(baseP),*[counts[k] for k in ('cliques','complete','fullcap','anchorRows','anchorPairs')],flush=True)
 return ct
rejected=0
for s,n in reps:
 g=max(components(s),key=len);ct=physical(g)
 if not ct['ext_host'] and not ct['int_host']:rejected+=n
 print('physical',s,n,len(g),dict(ct),flush=True)
print('physical summary',rejected,flush=True)
