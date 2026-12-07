import itertools,sys,numpy as np
from collections import defaultdict
from functools import lru_cache
N=729; V=np.array([[(a//3**i)%3 for i in range(6)] for a in range(N)],dtype=np.int16);P=3**np.arange(6,dtype=np.int16)
add=((V[:,None,:]+V[None,:,:])%3)@P;neg=(-V%3)@P
pr=np.minimum(np.arange(N),neg);A=[1,3,9,27]
ends=lambda a,b:{int(pr[add[a,b]]),int(pr[add[a,neg[b]]])}

def setup(row):
 S=row['points']+row['extra']; SS=set(S); y=S[4];T=S[14:];assert len(T)==5
 used=set();owned=set();cross=[]
 for i,j,b,c in row['pair_hosts']:
  sh={A[i],A[j],b,c}; vec={int(add[add[x,y0],z]) for x,y0,z in itertools.product((0,A[i],neg[A[i]]),(0,A[j],neg[A[j]]),(0,b,neg[b]))}; ns=set(map(int,pr[list(vec)]))-{0}-sh
  assert len(ns)==9 and not ns&owned
  owned|=ns;used|={tuple(sorted(t)) for t in itertools.combinations(sh,2)}
 for i,a in enumerate(A):
  for b in S[4:]:
   if tuple(sorted((a,b))) not in used:cross.append(tuple(sorted((a,b))))
 for a,b in itertools.combinations(T,2):cross.append(tuple(sorted((a,b))))
 for b in row['extra']:cross.append(tuple(sorted((y,b))))
 for a,b in cross:
  ns=ends(a,b);assert len(ns)==2 and not ns&(owned|SS);owned|=ns
 assert len(cross)==48 and len(owned)==150
 D=A+T; F={0}|SS|{int(neg[s]) for s in S}; E={r for r in range(1,N) if pr[r] not in owned|SS}
 lines={r:{int(add[r,s0]):s for s in D for s0 in (s,neg[s])} for r in E}
 E=sorted(r for r in E if not (set(lines[r])&F))
 # crossing labels with two universal inside neighbours
 C=set(cross); spans={ab:{int(add[x,y0]) for x,y0 in itertools.product((0,ab[0],neg[ab[0]]),(0,ab[1],neg[ab[1]]))} for ab in C}
 edges=[]; forced=[]; witnesses={}
 for r,t in itertools.combinations(E,2):
  if t==neg[r] or {t,int(neg[t])}&lines[r].keys() or {r,int(neg[r])}&lines[t].keys():continue
  # For all 19 inside positives, cap forbids r-t projecting to one of them, not just universal ones.
  if pr[add[r,neg[t]]] in SS:continue
  L={(tuple(sorted((lines[r][z],lines[t][z])))) for z in lines[r].keys()&lines[t].keys()}
  if L:
   if len(L)!=1:continue
   ab=next(iter(L))
   if ab not in C:continue
   cell={int(add[r,h]) for h in spans[ab]};assert t in cell
   if cell& (F|{int(neg[r]),int(neg[t])}):continue
   forced.append((r,t,ab[0],ab[1]));witnesses[(r,t)]=sorted(cell-{r,t})
  edges.append((r,t))
 return dict(E=E,edges=edges,forced=forced,witnesses=[[r,t,w] for (r,t),w in witnesses.items()],S=S,D=D,cross=cross,owned=sorted(owned))

def bitset(xs):return sum(1<<int(x) for x in set(xs))
def span(a,b):return {int(add[x,y]) for x,y in itertools.product((0,a,neg[a]),(0,b,neg[b]))}
def run(c,row):
 g=setup(row);E=g['E'];S=set(g['S']);D=g['D'];n=len(E);G={r:0 for r in E};forced={(r,t):(a,b) for r,t,a,b in g['forced']}
 for r,t in g['edges']:G[r]|=1<<t;G[t]|=1<<r
 labs=sorted(map(tuple,g['cross']));label_by_diff={};spaces=[];dirs=[]
 for i,(a,b) in enumerate(labs):
  W=span(a,b);spaces.append(W);dirs.append(set(map(int,pr[list(W)]))-{0})
  for d in ends(a,b):assert d not in label_by_diff;label_by_diff[d]=i
 F={0}|S|{int(neg[s]) for s in S};blocked=defaultdict(int);projected=defaultdict(int)
 for u in E:
  for z in {u,int(neg[u])}|{int(add[u,d]) for d in D}|{int(add[u,neg[d]]) for d in D}:blocked[z]|=1<<u
  projected[int(pr[u])]|=1<<u
 opt=[[] for l in labs]
 for r,t in g['edges']:
  l=label_by_diff.get(int(pr[add[r,neg[t]]]))
  if l is None or forced.get((r,t),labs[l])!=labs[l]:continue
  W={int(add[r,w]) for w in spaces[l]};assert t in W
  if W&F or int(neg[r]) in W or int(neg[t]) in W:continue
  blocked_mask=0
  for z in W:blocked_mask|=blocked[z]
  for d in dirs[l]:blocked_mask|=projected[d]
  good=(G[r]&G[t]&~blocked_mask)|(1<<r)|(1<<t)
  opt[l].append((r,t,bitset(W),good))
 # Independent on-demand triple and quartet predicates from physical ownership.
 F0=set(g['owned'])-set(label_by_diff);FO=set(g['owned']);Ts=set(g['S'][14:17]);opt_map={(r,t):(l,cell,good) for l,os in enumerate(opt) for r,t,cell,good in os if (r,t) in forced}
 assert set(opt_map)==set(forced)
 @lru_cache(None)
 def tri0(a,b,c):
  q=int(add[add[a,b],c]);pairs=[((a,b),c),((a,c),b),((b,c),a)]
  if not q:return True
  fs=[(e,u,opt_map[e]) for e,u in pairs if e in opt_map]
  if not fs:return False
  if any(not (o[2]>>u&1) for e,u,o in fs):return True
  if pr[add[a,b]]==pr[c] or pr[add[a,neg[b]]]==pr[c]:return True
  d=int(pr[q])
  if d in D:
   if d not in Ts:return True
   W=span(int(add[b,neg[a]]),int(add[c,neg[a]]));dirs0=set(map(int,pr[list(W)]))-{0,d};cell={int(add[a,w]) for w in W}
   if dirs0&(S|FO) or cell&(F|{int(neg[z]) for z in (a,b,c)}):return True
  return any(int(pr[add[e[0],neg[e[1]]]]) in F0 or int(pr[add[e[0],e[1]]]) in S for e,u,o in fs)
 def tri(a,b,c):return tri0(*sorted((a,b,c)))
 @lru_cache(None)
 def qua0(a,b,c,d):
  for e,f in [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]:
   if e in opt_map and f in opt_map:
    u,v=opt_map[e],opt_map[f]
    if u[0]==v[0] or u[1]&v[1]:return True
  return False
 def qua(a,b,c,d):return qua0(*sorted((a,b,c,d)))
 # Exhaust all five-point codes from scratch.  No prior high-code support or capacity table is used.
 codes=[[] for _ in range(9)]
 for j in range(9):
  def scan(x,pool):
   if len(x)==5:codes[j].append(x);return
   if len(x)+len(pool)<5:return
   for i,r in enumerate(pool):
    if any(tri(a,b,r) for a,b in itertools.combinations(x,2)) or any(qua(a,b,d,r) for a,b,d in itertools.combinations(x,3)):continue
    scan(x+(r,),[t for t in pool[i+1:] if G[r]>>t&1])
  scan((),[r for r in E if r//81==j])
 def compatible(x,y):
  if any(not(G[a]>>b&1) for a in x for b in y):return False
  xp=list(itertools.combinations(x,2));xt=list(itertools.combinations(x,3));yp=list(itertools.combinations(y,2));yt=list(itertools.combinations(y,3))
  return not (any(tri(*p,z) for p in xp for z in y) or any(tri(*p,z) for p in yp for z in x) or any(qua(*p,z) for p in xt for z in y) or any(qua(*p,z) for p in yt for z in x) or any(qua(*p,*q) for p in xp for q in yp))
 count=0;small=0;fail=0
 for j,k in itertools.combinations(range(9),2):
  for a in codes[j]:
   for b in codes[k]:
    if not compatible(a,b):continue
    count+=1;x=tuple(sorted(a+b));xs=set(x);mask=bitset(x)
    allowed=xs|{r for r in E if r//81 not in (j,k) and compatible(x,(r,))}
    if len(allowed)<18:small+=1;continue
    for l,options in enumerate(opt):
     for r,t,cell,good in options:
      if r not in allowed or t not in allowed or mask&~good:continue
      if compatible(x,tuple(z for z in (r,t) if z not in xs)):break
     else:fail+=1;break
    else:raise AssertionError(('unexcluded',c,j,k,a,b))
 assert count==small+fail
 print(c,sum(map(len,codes)),count,small,fail,flush=True)
DATA="""12
1 3 9 27 81 94 112 134 253 263 362 374 449 423 159 473 430 274 330
2 3 94 112
0 2 253 263
1 2 362 374
0 3 134 159
1 3 449 473
0 1 423 430
1 3 9 27 81 94 112 134 253 263 362 374 449 423 159 473 430 274 460
2 3 94 112
0 2 253 263
1 2 362 374
0 3 134 159
1 3 449 473
0 1 423 430
1 3 9 27 81 94 112 134 253 263 362 374 449 423 155 444 478 276 328
2 3 94 112
0 2 253 263
1 2 362 374
1 3 134 155
0 1 449 444
0 3 423 478
1 3 9 27 81 94 112 134 253 263 362 374 449 423 155 444 478 328 464
2 3 94 112
0 2 253 263
1 2 362 374
1 3 134 155
0 1 449 444
0 3 423 478
1 3 9 27 81 94 112 134 253 263 400 333 478 475 159 376 338 305 353
2 3 94 112
0 2 253 263
1 2 478 475
0 3 134 159
1 3 400 376
0 1 333 338
1 3 9 27 81 94 112 134 253 263 400 333 478 475 159 376 338 305 408
2 3 94 112
0 2 253 263
1 2 478 475
0 3 134 159
1 3 400 376
0 1 333 338
1 3 9 27 81 94 112 134 253 263 400 333 478 475 155 402 362 300 413
2 3 94 112
0 2 253 263
1 2 478 475
1 3 134 155
0 1 400 402
0 3 333 362
1 3 9 27 81 94 112 134 253 263 400 333 478 475 155 402 362 358 413
2 3 94 112
0 2 253 263
1 2 478 475
1 3 134 155
0 1 400 402
0 3 333 362
1 3 9 27 81 94 112 134 296 310 366 376 478 475 159 291 253 249 378
2 3 94 112
0 2 366 376
1 2 478 475
0 3 134 159
0 1 296 291
1 3 310 253
1 3 9 27 81 94 112 134 296 310 366 376 478 475 159 291 253 378 437
2 3 94 112
0 2 366 376
1 2 478 475
0 3 134 159
0 1 296 291
1 3 310 253
1 3 9 27 81 94 112 134 296 310 366 376 478 475 155 267 308 244 432
2 3 94 112
0 2 366 376
1 2 478 475
1 3 134 155
0 3 296 267
0 1 310 308
1 3 9 27 81 94 112 134 296 310 366 376 478 475 155 267 308 383 432
2 3 94 112
0 2 366 376
1 2 478 475
1 3 134 155
0 3 296 267
0 1 310 308
"""
if __name__=='__main__':
 it=iter(map(int,DATA.split()));n=next(it)
 for c in range(n):
  S=[next(it) for _ in range(19)];hosts=[[next(it) for _ in range(4)] for _ in range(6)]
  if len(sys.argv)==1 or c in list(map(int,sys.argv[1:])):run(c,dict(points=S[:17],extra=S[17:],pair_hosts=hosts))
 assert next(it,None) is None
