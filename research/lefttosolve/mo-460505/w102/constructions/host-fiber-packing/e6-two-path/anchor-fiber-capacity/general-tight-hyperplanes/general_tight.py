"""Independent coordinate-array and integer-set replay of the tight hyperplanes.
Usage: python general_tight.py FIRST LAST MAXDOMAIN (zero-based row range).
"""
import itertools,json,sys
from collections import Counter
import numpy as np
N=3**7; pw=3**np.arange(7); D=((np.arange(N)[:,None]//pw)%3).astype(np.int16)
neg=(-D%3)@pw; j=np.argmax(D!=0,axis=1); C=np.where(D[np.arange(N),j]==2,neg,np.arange(N)).astype(np.int16)
P=np.flatnonzero((C==np.arange(N))&(np.arange(N)>0)); Pset=set(map(int,P)); A=(1,3,9,27,81); AA=set(A)
raw=np.zeros((N,N),dtype=np.int16)
for k in range(7): raw+=((D[:,k,None]+D[None,:,k])%3)*3**k
plus=C[raw]; minus=plus[:,neg]; del raw
# Coordinate rows for all hyperplanes; every nonzero linear form up to sign.
HH=(D[P]@D[P].T%3==0); assert (HH.sum(1)==364).all()
loc={int(x):i for i,x in enumerate(P)}

def bs(v):return sum(1<<int(x) for x in set(v))
def items(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m^=b

def sec(a,b):return (1<<int(plus[a,b])) | (1<<int(minus[a,b]))
def ends(x):return union(sec(a,x) for a in A if a!=x)
def union(seq):
 m=0
 for s in seq:m|=s
 return m
EM={int(x):ends(int(x)) for x in P}
ALL=bs(P)
Hmask=[bs(P[v]) for v in HH]

def cap(S):
 m=bs(S)
 return all(not sec(x,y)&m for x,y in itertools.combinations(S,2))
def span3(x,y,z):
 # Three independent projective points: all 13 normalized directions.
 u=int(plus[x,y]);v=int(minus[x,y]);return bs((x,y,z,u,v,plus[x,z],minus[x,z],plus[y,z],minus[y,z],plus[u,z],minus[u,z],plus[v,z],minus[v,z]))

def span_roster(s):
 h=span3(*s[:3]);assert h.bit_count()==13 and h>>s[3]&1;return h

def projection(p):
 k=next(i for i in range(7) if D[p,i]); assert D[p,k]==1
 x=C[((D-D[:,k,None]*D[p])%3)@pw]
 return [1<<int(v) for v in x]

def run(row,r,lim):
 L,Y,K,rosters=row;L=set(L);Y=set(Y);K=set(K);Tknown=K-AA-L-Y
 k=bs(K);ab=bs(A);lb=bs(L);yb=bs(Y);tk=bs(Tknown)
 fixed=[(span_roster(s),bs(s)) for s in rosters];H=union(h for h,s in fixed);F=union([*(EM[x] for x in K),*(h&~s for h,s in fixed)])
 capk=union(sec(x,y) for x,y in itertools.combinations(K,2)); assert not capk&k
 owned=[union(s&~ab for h,s in fixed if s>>a&1) for a in A]
 mult={x:sum(x in s for s in rosters) for x in Tknown}
 base=[x for x in Pset if not ((k|H|capk)>>x&1) and not EM[x]&(F|H)]
 for p in sorted(Pset):
  if (k|H|capk)>>p&1:continue
  anc=union(sec(p,x) for x in K)
  if anc&(F|H):continue
  pool=sorted(x for x in base if x!=p and not (anc>>x&1) and not sec(p,x)&(F|H|k) and not EM[x]&anc)
  # Independent domain-size selection over every form through p.
  hids=np.flatnonzero(HH[:,loc[p]]); counts=HH[np.ix_(hids,[loc[x] for x in pool])].sum(1)
  chosen=hids[counts<=lim]
  if not len(chosen):continue
  qm=projection(p)
  def proj(m):return union(qm[x] for x in items(m))
  for hi in chosen:
   f=int(P[hi]);h=Hmask[hi];T=[x for x in pool if h>>x&1];n=len(T);assert n<=30
   ac=(h&ab).bit_count(); fd=F&h;fp=proj(fd);pa=k|(1<<p);pc=capk|anc
   weight=12+4*(ab&h).bit_count()+(lb&h).bit_count()+2*(yb&h).bit_count()+3*(tk&h).bit_count(); assert (weight-24)%3==0
   fixedn=sum(not hh&~h for hh,s in fixed)
   known=[(k&h&~(ab|o)).bit_count() for o in owned]+[(yb&h).bit_count()+sum(4+mult[x] for x in Tknown if h>>x&1)]
   EP=[sec(p,x) for x in T];EE=[EM[x] for x in T];foot=[EP[i]|EE[i]|(1<<x) for i,x in enumerate(T)]; eD=[e&h for e in EE]
   # Enumerate all planes spanned by noncollinear triples of available points,
   # independently of the C++ fourth-vertex iteration. Vectorize the 13
   # points and deduplicate spans, then enumerate four-subsets per plane.
   opts=sorted(set(items(k&h))|set(T));tri=np.array(list(itertools.combinations(opts,3)),dtype=np.int16)
   x,y,z=tri.T; good=(plus[x,y]!=z)&(minus[x,y]!=z);x,y,z=tri[good].T;u=plus[x,y];v=minus[x,y]
   pp=np.stack((x,y,z,u,v,plus[x,z],minus[x,z],plus[y,z],minus[y,z],plus[u,z],minus[u,z],plus[v,z],minus[v,z]),axis=1)
   pp.sort(axis=1); pp=np.unique(pp,axis=0); optset=set(opts)
   cand=[]
   for pp0 in pp:
    ss=set(map(int,pp0));hh=bs(ss)
    if hh&((1<<p)|anc):continue
    common=[(hh&g,s) for g,s in fixed]
    if any(i.bit_count()>1 or i&~s for i,s in common):continue
    if any(sec(a,x)&hh and (a not in ss or x not in ss) for a in A for x in K-{a}):continue
    for rr in itertools.combinations(sorted(ss&optset),4):
     S=set(rr);sb=bs(S); a=S&AA
     if len(a)>1 or (not a and S&L) or (hh&k)!=(sb&k) or not cap(rr):continue
     if any(i&~sb for i,s in common):continue
     if any(sec(a0,x)&hh and not {a0,x}<=S for a0 in A for x in (K|S)-{a0}):continue
     non=hh&~sb;pr=proj(non)
     if (pr|fp).bit_count()>84:continue
     need=bad=0
     for i,t in enumerate(T):
      if t in S:need|=1<<i
      if (t in ss and t not in S) or EP[i]&hh or any(sec(a0,t)&hh and not {a0,t}<=S for a0 in A):bad|=1<<i
     if need&bad:continue
     kind=A.index(next(iter(a))) if a else 5
     cand.append((hh,sb,non,pr,need,bad,kind))
   # Order independent: mask-index adjacency for exact set packing.
   nc=len(cand);adj=[0]*nc;typ=[0]*6
   for i,(hh,sb,non,pr,need,bad,kind) in enumerate(cand):
    typ[kind]|=1<<i
    for j in range(i):
     g,ss,*_=cand[j];common=hh&g
     if common.bit_count()<=1 and not common&~(sb&ss):adj[i]|=1<<j;adj[j]|=1<<i
   stat=Counter();survivors=[];maxgood=0
   # Pair compatibility independent of the incremental C++ used set.
   graph=[0]*n
   for i,x in enumerate(T):
    for j in range(i):
     y=T[j]
     if not foot[i]&foot[j] and not sec(x,y)&pa:graph[i]|=1<<j;graph[j]|=1<<i
   def check(mask,ef,ep):
    nonlocal maxgood
    stat['cap']+=1;sz=mask.bit_count();outside=(5-ac)*(17-sz);fr=fd|ef;pr=fp|ep
    def amax(rr,rp):
     fmin=max(rp.bit_count(),(rr.bit_count()+outside+2)//3)
     return -1 if fmin>84 else (84-fmin)//3
    am=amax(fr,pr)
    if am<0:stat['fibre']+=1;return
    total=(weight-24)//3+sz;low=[];up=[]
    for i,a in enumerate(A):
     s=known[i]+sz
     if h>>a&1:low.append(max(0,(s-7)//2));up.append(min(8,s//3))
     else:
      if s>16:stat['host']+=1;return
      low.append(0);up.append(0)
    s=known[5]+4*sz;low.append(max(0,(s-43)//2));up.append(min(22,s//4))
    req=max(sum(low),total-fixedn-am)
    if any(l>u for l,u in zip(low,up)) or total<fixedn+sum(low):stat['host']+=1;return
    av=0
    for i,(hh,sb,non,rp,need,bad,kind) in enumerate(cand):
     if not need&~mask and not bad&mask and up[kind] and amax(fr|non,pr|rp)>=0:av|=1<<i
    maxgood=max(maxgood,av.bit_count())
    if av.bit_count()<req or any((av&m).bit_count()<l for m,l in zip(typ,low)):stat['host']+=1;return
    # Choose a deficient host type if possible; else branch on any vertex.
    # The ordered include/exclude recursion covers every subset meeting
    # quotas, even when the search order differs from the C++ replay.
    def pack(av,ct,rr,rp):
     r=sum(ct);a=amax(rr,rp)
     if a<0 or r+fixedn>total:return False
     if r+fixedn+a>=total and all(x>=y for x,y in zip(ct,low)):return True
     if r+fixedn+av.bit_count()+a<total:return False
     if any(ct[i]+(av&typ[i]).bit_count()<low[i] for i in range(6)):return False
     for i in range(6):
      if ct[i]>=up[i]:av&=~typ[i]
     deficient=[i for i in range(6) if ct[i]<low[i]]
     rr0=av&typ[min(deficient,key=lambda i:(av&typ[i]).bit_count())] if deficient else av
     while rr0:
      bit=rr0&-rr0;rr0^=bit;i=bit.bit_length()-1;av^=bit
      hh,sb,non,pr0,need,bad,kind=cand[i];cc=ct.copy();cc[kind]+=1
      if pack(av&adj[i],cc,rr|non,rp|pr0):return True
     return False
    if not pack(av,[0]*6,fr,pr):stat['pack']+=1;return
    survivors.append(mask)
   eproj=[proj(e) for e in eD]
   # Enumerate graph cliques with explicit 3-new-point collinearity check.
   def visit(rem,mask,ss,pairs,ef,ep):
    check(mask,ef,ep)
    if mask.bit_count()==17:return
    while rem:
     bit=rem&-rem;rem^=bit;i=bit.bit_length()-1;x=T[i]
     if (pairs>>x)&1:continue
     # pairs contains every short-pair endpoint for previously chosen T,
     # plus the known set and anchor. Pair graph handles all mixed triples.
     pp=union(sec(x,y) for y in items(ss))
     visit(rem&graph[i],mask|bit,ss|(1<<x),pairs|pp,ef|eD[i],ep|eproj[i])
   visit((1<<n)-1,0,0,0,0,0)
   survivors.sort();print(r,p,f,*survivors,file=sys.stderr,flush=True);hashv=14695981039346656037
   for m in survivors:hashv=((hashv^m)*1099511628211)&((1<<64)-1)
   print(r,p,f,n,fp.bit_count(),ac,nc,stat['cap'],stat['fibre'],stat['host'],stat['pack'],len(survivors),max((m.bit_count() for m in survivors),default=-1),maxgood,hashv,flush=True)

if __name__=='__main__':
 first,last,lim=map(int,sys.argv[1:]);rows=json.load(open('four-classes.json'))
 for r in range(first,last):run(rows[r],r,lim)
