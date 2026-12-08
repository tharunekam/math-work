"""Independent exact certificate replay, no optimization package."""
import itertools,json,glob,sys
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
N=2187
pw=[3**i for i in range(7)]
d=[tuple(x//v%3 for v in pw) for x in range(N)]
def enc(v):return sum(x*p for x,p in zip(v,pw))
def normal(v):
 if not any(v):return 0
 s=next(x for x in v if x);return enc([s*x%3 for x in v])
P=[x for x in range(1,N) if normal(d[x])==x]
assert len(P)==1093
A={1,3,9,27,81}
@lru_cache(None)
def sec(x,y):return frozenset(normal([(a+s*b)%3 for a,b in zip(d[x],d[y])]) for s in (1,2))
@lru_cache(None)
def E(x):return set().union(*(sec(a,x) for a in A-{x}))
def hyper(f):return {x for x in P if sum(a*b for a,b in zip(d[f],d[x]))%3==0}
H={f:hyper(f) for f in P}
def plane(s):
 v=[d[x] for x in s[:3]]
 return {normal([sum(c*w[i] for c,w in zip(co,v))%3 for i in range(7)]) for co in itertools.product(range(3),repeat=3)}-{0}
rows=json.load(open('four-classes.json'))
certs=defaultdict(dict)
for f in glob.glob('cert-*.json'):
 c=json.load(open(f));certs[c['row']][c['p']]=c
for r,cs in sorted(certs.items()):
 L,Y,K,rosters=rows[r];L,Y,K=set(L),set(Y),set(K);Tk=K-A-L-Y;fixed=[(plane(s),set(s)) for s in rosters];assert all(len(h)==13 and s<=h for h,s in fixed)
 U=set().union(*(h for h,s in fixed));F=set().union(*(E(x) for x in K),*(h-s for h,s in fixed));C=set().union(*(sec(x,y) for x,y in itertools.combinations(K,2)))
 pp=[p for p in P if p not in K|U|C and not set().union(*(sec(p,x) for x in K))&(F|U)]
 assert set(cs)<=set(pp)
 print('ROW',r,'anchors',len(pp),'certificates',len(cs),flush=True)
 for p,c in sorted(cs.items()):
  anc=set().union(*(sec(p,x) for x in K))
  pool=[t for t in P if t not in K|U|C|anc|{p} and not E(t)&(F|U|anc) and not sec(p,t)&(F|U|K)]
  active=set(pool);pairs=[]
  assert sorted(active)==c['active'] and pairs==c['pairs']
  cov=Counter();cost=0;den=c['den'];assert den>0
  def quota(f):
   D=H[f];a=len(A&D);hp=p in D;W=4*a+len(L&D)+2*len(Y&D)+3*len(Tk&D)+12*hp;assert (W-24)%3==0
   fixedn=sum(h<=D for h,s in fixed);fp=0
   if hp:
    q=set();pivot=next(i for i,x in enumerate(d[p]) if x)
    for x in F&D:q.add(normal([(u-d[x][pivot]*v)%3 for u,v in zip(d[x],d[p])]))
    assert 0 not in q;fp=len(q)
   poss=[]
   for n in range(18):
    if n>sum(t in D for t in pool) or 17-n>sum(t not in D for t in pool):continue
    low=high=fixedn;ok=True
    for aa in A:
     assigned=set().union(*(s for h,s in fixed if aa in s))-A
     s=len((K-A-assigned)&D)+n
     if aa in D:
      l=max(0,-(-(s-8)//2));u=min(8,s//3);ok &= l<=u;low+=l;high+=u
     else:ok &= s<=16
    s0=len(Y&D)+sum(4+sum(x in s for h,s in fixed) for x in Tk&D)+4*n
    l=max(0,-(-(s0-44)//2));u=min(22,s0//4);ok &= l<=u;low+=l;high+=u
    am=0
    if hp:
     m=max(fp,-(-(len(F&D)+2*a*n+(5-a)*(17-n))//3));am=(84-m)//3
    total=(W-24)//3+n
    if ok and am>=0 and low<=total<=high+am:poss.append(n)
   assert poss
   lo,hi=min(poss),max(poss)
   return lo,hi
  for i,w in c['weights']:
   assert isinstance(w,int) and w>=0 and 0<=i<3*len(P)+len(pairs)
   if i<len(P):
    x=P[i];b=1;covered={t for t in active if x in E(t)|sec(p,t)|{t}}
   elif i<3*len(P):
    f=P[i%len(P)];lo,hi=quota(f)
    if i<2*len(P):b=hi;covered=active&H[f]
    else:b=17-lo;covered=active-H[f]
   else:b=1;covered=active&set(pairs[i-3*len(P)])
   cost+=b*w
   for t in covered:cov[t]+=w
  assert min(cov[t] for t in active)>=den and cost==c['cost'] and cost<17*den
  print(r,p,len(active),min(cov[t] for t in active),cost,flush=True)
