"""Independent Python replay of the corrected anchor packing; no node cutoff."""
from graph import *
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import sys

def bit(xs):return sum(1<<int(x) for x in set(xs))
def ids(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m-=b
def span2(a,b):return {int(add[x,y]) for x in (0,a,neg[a]) for y in (0,b,neg[b])}

def run(k):
 row=dict(points=[1,3,9,27,81,94,112,134,253,263,362,374,449,423,159,473,430],extra=[274,(330,460)[k]],pair_hosts=[[2,3,94,112],[0,2,253,263],[1,2,362,374],[0,3,134,159],[1,3,449,473],[0,1,423,430]])
 g=setup(row);E=g['E'];S=set(g['S']);D=g['D'];T=set(g['S'][14:17]);F=set(g['owned']);Faff={0}|S|{int(neg[s]) for s in S};G=defaultdict(set);forced={(r,t):(a,b) for r,t,a,b in g['forced']}
 for r,t in g['edges']:G[r].add(t);G[t].add(r)
 adj={r:bit(G[r]) for r in E};pool=bit(E);cm=[bit(r for r in E if r//81==c) for c in range(9)];cells=[list(ids(c)) for c in cm];focus=cells[0]+cells[1];focusset=set(focus)
 def viable(a,p):
  if p&~a:return False
  for c in cm:
   x=p&c;b=a&c;n=x.bit_count()
   if n>2 or b.bit_count()<2:return False
   if n==2:
    r,t=ids(x)
    if not adj[r]>>t&1:return False
   elif n==1:
    if not adj[next(ids(x))]&b:return False
   elif not any(adj[r]&b for r in ids(b)):return False
  return True
 blocked=defaultdict(int);secants=defaultdict(int);projected=defaultdict(int)
 for u in E:
  for z in {int(add[u,s]) for s in D}|{int(add[u,neg[s]]) for s in D}:secants[z]|=1<<u
  for z in (u,int(neg[u])):blocked[z]|=1<<u
  projected[int(pr[u])]|=1<<u
 for z in secants:blocked[z]|=secants[z]
 # option: kind, inside mask, outside mask, affine mask, projective mask, allowed outside mask
 opts=[];seen=set();slot=defaultdict(set)
 def make(I,O,W,L,kind):
  ib,ob,wb,lb=map(bit,(I,O,W,L));key=(kind,ib,ob,wb,lb)
  if key in seen:return
  seen.add(key);allow=pool
  if kind==0:
   for z in W:allow&=~secants[z]
   relevant=[r for r in focus if r in W and allow>>r&1]
   if not relevant:return
  else:
   for r in O:allow&=adj[r]
   for z in W:allow&=~blocked[z]
   for z in L:allow&=~projected[z]
   allow|=ob;relevant=focusset&set(O)
  if not viable(allow,ob):return
  h=len(opts);opts.append((*key,allow))
  for r in relevant:
   for d in ([-1] if kind==0 else I):slot[d,r].add(h)
 # Different enumeration: find each two-inside choice via difference endpoints,
 # and each three-outside choice via its sum (not solving for third vector).
 look={};spaces={}
 for a,b in g['cross']:
  lab=tuple(sorted((a,b)));spaces[lab]=span2(a,b)
  for d in ends(a,b):assert d not in look;look[d]=lab
 for r,t in g['edges']:
  if r>=162:continue
  lab=look.get(int(pr[add[r,neg[t]]]))
  if lab is None or forced.get((r,t),lab)!=lab:continue
  W={int(add[r,w]) for w in spaces[lab]}
  if W&(Faff|{int(neg[r]),int(neg[t])}):continue
  L={int(pr[w]) for w in spaces[lab]}-{0};make(lab,(r,t),W,L,2)
 poss=set()
 for r in focus:
  for t,u in combinations(sorted(G[r]),2):
   if u not in G[t] or any(tuple(sorted(e)) in forced for e in ((r,t),(r,u),(t,u))):continue
   d=int(pr[add[add[r,t],u]])
   if d in T:poss.add((d,*sorted((r,t,u))))
 for d,r,t,u in sorted(poss):
  W0=span2(int(add[t,neg[r]]),int(add[u,neg[r]]))
  if len(W0)!=9:continue
  L={int(pr[w]) for w in W0}-{0};assert d in L
  if (L-{d})&(S|F):continue
  W={int(add[r,w]) for w in W0}
  if W&(Faff|{int(neg[z]) for z in (r,t,u)}):continue
  make((d,),(r,t,u),W,L,1)
 for r in focus:
  for t in range(1,N):
   if int(pr[t])!=t:continue
   W=span2(r,t)
   if len(W)!=9:continue
   L={int(pr[z]) for z in W}-{0}
   if L&F:continue
   make(L&S,(),W,L,0)
 print('OPTIONS',k,len(opts),flush=True)
 @lru_cache(maxsize=2000000)
 def compatible(h,j):
  if h==j:return True
  a,I,O,W,L,g=opts[h];b,i,o,w,l,q=opts[j]
  if a==b==0:return W&w==1 and not L&l
  if a==b==2 and I==i:return False
  # common marked points can occur in either chart, at most one in total.
  c=I&i;common=O&o if a and b else (W&o if not a else w&O)
  if c.bit_count()+common.bit_count()>1:return False
  if (W&w&~common) or (L&l&~c) or (O&~q) or (o&~g):return False
  return True
 def test(code):
  X=bit(code);allow=pool
  for r in code:allow&=adj[r]|(1<<r)
  for c in cm:
   if (X&c).bit_count()==2:allow&=~c|X
  for r,t in combinations(sorted(code),2):
   lab=forced.get((r,t))
   if lab is None:continue
   W={int(add[r,z]) for z in spaces[lab]};L={int(pr[z]) for z in spaces[lab]}-{0};good=adj[r]&adj[t]
   for z in W:good&=~blocked[z]
   for z in L:good&=~projected[z]
   allow&=good|bit((r,t))
  if not viable(allow,X):return False
  def valid(h):
   a,I,O,W,L,g=opts[h]
   if X&~g or O&~allow or not viable(allow&g,X|O):return False
   if not a and any(W>>r&1 and W>>t&1 and (r,t) in forced for r,t in combinations(sorted(code),2)):return False
   return True
  ds=[set(h for h in slot[d,r] if valid(h)) for r in code for d in (*D,-1)]
  if not all(ds):return False
  def search(ds):
   while all(ds):
    fixed={next(iter(d)) for d in ds if len(d)==1};p=X;am=allow
    for h in fixed:p|=opts[h][2];am&=opts[h][5]
    if not viable(am,p):return False
    for d in T:
     if sum(opts[h][0]==1 and opts[h][1]>>d&1 for h in fixed)>2:return False
    if any(opts[h][0]==0 and opts[h][1].bit_count()+(p&opts[h][3]).bit_count()>3 for h in fixed):return False
    for c in cm:
     if (p&c).bit_count()==2:am&=~c|p
    dd=[{h for h in d if not (opts[h][2]&~am or p&~opts[h][5])} for d in ds]
    if not all(dd):return False
    def support(h,j):
     return compatible(min(h,j),max(h,j)) and all(((X|opts[h][2]|opts[j][2])&c).bit_count()<=2 for c in cm)
    nd=[{h for h in d if all(i==j or any(support(h,o) for o in other) for j,other in enumerate(dd))} for i,d in enumerate(dd)]
    if nd==ds:break
    ds=nd
   if not all(ds):return False
   if all(len(d)==1 for d in ds):return True
   i=min((i for i,d in enumerate(ds) if len(d)>1),key=lambda i:len(ds[i]))
   for h in sorted(ds[i]):
    dd=ds.copy();dd[i]={h}
    if search(dd):return True
   return False
  return search(ds)
 total=0;witness=[];expanded=0;remain=[]
 for r,t in g['edges']:
  if t>=81:continue
  total+=1
  if test((r,t)):
   witness.append((r,t));print('WITNESS',k,r,t,flush=True)
   for u,v in combinations(sorted(G[r]&G[t]&set(cells[1])),2):
    if v not in G[u]:continue
    expanded+=1
    if test((r,t,u,v)):remain.append((r,t,u,v))
  if total%25==0:print('PROGRESS',k,total,expanded,flush=True)
 print('PAIR',k,total,witness,expanded,remain,flush=True)
 assert not remain
if __name__=='__main__':
 for k in map(int,sys.argv[1:] or ['0','1']):run(k)
