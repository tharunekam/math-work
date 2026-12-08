"""Independent exact replay: no optimization or array package."""
import itertools,json,glob,sys
from collections import Counter,defaultdict
from functools import lru_cache
N=2187;pw=[3**i for i in range(7)];d=[tuple(x//v%3 for v in pw) for x in range(N)]
def enc(v):return sum(x*p for x,p in zip(v,pw))
def normal(v):
 if not any(v):return 0
 s=next(x for x in v if x);return enc([s*x%3 for x in v])
P=[x for x in range(1,N) if normal(d[x])==x];assert len(P)==1093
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
rows=json.load(open('four-classes.json'));certs=defaultdict(dict)
for f in glob.glob('branch-*.json'):
 c=json.load(open(f));assert c['p'] not in certs[c['row']];certs[c['row']][c['p']]=c
for r,cs in sorted(certs.items()):
 L,Y,K,rosters=rows[r];L,Y,K=set(L),set(Y),set(K);Tk=K-A-L-Y;fixed=[(plane(s),set(s)) for s in rosters];assert all(len(h)==13 and s<=h for h,s in fixed)
 U=set().union(*(h for h,s in fixed));F=set().union(*(E(x) for x in K),*(h-s for h,s in fixed));C=set().union(*(sec(x,y) for x,y in itertools.combinations(K,2)))
 pp=[p for p in P if p not in K|U|C and not set().union(*(sec(p,x) for x in K))&(F|U)]
 assert set(cs)<=set(pp)
 print('ROW',r,'anchors',len(pp),'certificates',len(cs),flush=True)
 for p,c in sorted(cs.items()):
  anc=set().union(*(sec(p,x) for x in K))
  pool=[t for t in P if t not in K|U|C|anc|{p} and not E(t)&(F|U|anc) and not sec(p,t)&(F|U|K)]
  active=set(pool);assert sorted(active)==c['active']
  @lru_cache(None)
  def quota(f):
   D=H[f];a=len(A&D);hp=p in D;W=4*a+len(L&D)+2*len(Y&D)+3*len(Tk&D)+12*hp;assert (W-24)%3==0
   fixedn=sum(h<=D for h,s in fixed);fp=0
   if hp:
    q=set();pivot=next(i for i,x in enumerate(d[p]) if x)
    for x in F&D:q.add(normal([(u-d[x][pivot]*v)%3 for u,v in zip(d[x],d[p])]))
    assert 0 not in q;fp=len(q)
   poss=[];inside=len(active&D)
   for n in range(18):
    if n>inside or 17-n>len(active)-inside:continue
    low=high=fixedn;ok=True
    for aa in A:
     assigned=set().union(*(s for h,s in fixed if aa in s))-A
     s=len((K-A-assigned)&D)+n
     if aa in D:
      l=max(0,-(-(s-8)//2));u=min(8,s//3);ok &= l<=u;low+=l;high+=u
     else:ok &= s<=16
    s0=len(Y&D)+sum(4+sum(x in s for s in rosters) for x in Tk&D)+4*n
    l=max(0,-(-(s0-44)//2));u=min(22,s0//4);ok &= l<=u;low+=l;high+=u
    am=0
    if hp:
     m=max(fp,-(-(len(F&D)+2*a*n+(5-a)*(17-n))//3));am=(84-m)//3
    total=(W-24)//3+n
    if ok and am>=0 and low<=total<=high+am:poss.append(n)
   assert poss
   return min(poss),max(poss)
  # Construct every nonnegative resource/quotient row, as sets of original indices.
  footprints=[E(t)|sec(p,t)|{t} for t in pool]
  allids=set(range(len(pool)));rows0=[];rhs=[]
  for x in P:
   rows0.append({i for i,fp in enumerate(footprints) if x in fp});rhs.append(1)
  for f in P:
   lo,hi=quota(f);rows0.append({i for i,t in enumerate(pool) if t in H[f]});rhs.append(hi)
  for i,f in enumerate(P):
   lo,hi=quota(f);rows0.append(allids-rows0[len(P)+i]);rhs.append(17-lo)
  seen=0;costs=[]
  def replay(tree,selected,omitted):
   global seen
   seen+=1
   assert not selected&omitted and selected|omitted<=allids
   goal=17-len(selected);assert goal>0
   b=[z-len(rr&selected) for z,rr in zip(rhs,rows0)]
   if 'neg'in tree:
    i=tree['neg'];assert isinstance(i,int) and 0<=i<len(b) and b[i]<0;return
   assert min(b)>=0
   left=allids-selected-omitted
   forced=left&set().union(*(rr for rr,z in zip(rows0,b) if z==0))
   if 'empty'in tree:
    assert set(tree['empty'])==forced==left;return
   if 'branch'in tree:
    assert set(tree['forced'])==forced
    i=tree['branch'];assert isinstance(i,int) and i in left-forced
    replay(tree['one'],selected|{i},omitted|forced)
    replay(tree['zero'],selected,omitted|forced|{i});return
   cert=tree['dual'];assert set(cert['forced'])==forced;left-=forced;assert left
   den=cert['den'];assert isinstance(den,int) and den>0
   coverage=Counter();cost=0
   for i,w in cert['weights']:
    assert isinstance(i,int) and isinstance(w,int) and 0<=i<len(b) and w>=0
    cost+=w*b[i]
    for j in rows0[i]&left:coverage[j]+=w
   assert min(coverage[j] for j in left)>=den and cost==cert['cost'] and cost<goal*den
   costs.append((goal,cost,den,min(coverage[j] for j in left)))
  replay(c['tree'],set(),set())
  print(r,p,len(pool),'nodes',seen,'leaves',costs,flush=True)
