from rank6 import *
import json

def runfinish(K,own,H,marks,Y,p):
 F=K|Y|set().union(*marks.values());union=set().union(*H.values());
 need=37-len(F)
 if need<0 or p in F|union or not cap(F|{p}):return 'base',0,0,0,[]
 if any(len(F&h)>4 for h in H.values()):return 'base',0,0,0,[]
 # Exact ownership for known A-secant endpoints, including A-A.
 def aset(t):return {a:set(sec(a,t)) for a in A if a!=t}
 V={t:aset(t) for t in F};anchor={q for t in F for q in sec(t,p)}
 res={q for v in V.values() for ss in v.values() for q in ss}
 if anchor&(union|res|F) or res&F:return 'base',0,0,0,[]
 def label(a,b):return tuple(sorted((A.index(a),A.index(b))))
 def compatible_sec(t,u,vt,vu):
  for a,ss in vt.items():
   for b,tt in vu.items():
    if a==b or not ss&tt:continue
    e=label(a,b)
    if not {t,u}<=H[e]:return False
  return True
 # Check collisions of known residual secants (two orientations of A-A are harmless).
 if any(not compatible_sec(t,u,V[t],V[u]) for t,u in combinations(F,2)):return 'base',0,0,0,[]
 C=[];vs=[];aps=[];rs=[];mem=[]
 for t in P7:
  if t in F|{p}|anchor|res|set(own) or any((F|{p}).intersection(sec(t,u)) for u in F|{p}):continue
  ht={e for e,h in H.items() if t in h}
  if any(len(F&H[e])==4 for e in ht):continue
  vt=aset(t);rt=set().union(*vt.values());at=set(sec(t,p))
  if at&(F|union|res|rt|anchor) or rt&(F|anchor|{p}):continue
  if any(q in h and (e not in ht or a not in h) for a,ss in vt.items() for q in ss for e,h in H.items()):continue
  if any(not compatible_sec(t,u,vt,vu) for u,vu in V.items()):continue
  C.append(t);vs.append(vt);aps.append(at);rs.append(rt);mem.append(ht)
 n=len(C);P=lambda z:sum(1<<i for i in z);adj=[0]*n
 for i,j in combinations(range(n),2):
  if aps[i]&(aps[j]|rs[j]|{C[j]}) or aps[j]&(rs[i]|{C[i]}) or C[i] in rs[j] or C[j] in rs[i]:continue
  if (F|{p}).intersection(sec(C[i],C[j])):continue
  if not compatible_sec(C[i],C[j],vs[i],vs[j]):continue
  adj[i]|=1<<j;adj[j]|=1<<i
 # Each missing roster point is in exactly one fixed pair host (intersections already marked).
 quotas={e:4-len(F&h) for e,h in H.items()};assert all(x in (0,1) for x in quotas.values())
 options=[P(i for i,h in enumerate(mem) if e in h) for e,q in quotas.items() if q]
 if any(not o for o in options):return 'empty',n,len(options),0,[]
 free=P(i for i,h in enumerate(mem) if not h)
 points=[P7.index(t) for t in C];pi={x:i for i,x in enumerate(P7)}
 footprints=[sum(1<<pi[q] for q in {t}|a|r) for t,a,r in zip(C,aps,rs)]
 assert all(footprints[i].bit_count()==15 for i,h in enumerate(mem) if not h)
 leaves=0;nodes=0;packing=0;witness=[]
 def add_ok(chosen,i):return all(not chosen.intersection(sec(C[i],x)) for x in chosen)
 def pack(pool,k,chosen):
  nonlocal packing,witness
  packing+=1
  if not k:witness=list(sorted(chosen));return True
  if pool.bit_count()<k:return False
  un=0;tmp=pool
  while tmp:
   b=tmp&-tmp;tmp-=b;un|=footprints[b.bit_length()-1]
  if un.bit_count()<15*k:return False
  while pool.bit_count()>=k:
   b=pool&-pool;pool-=b;i=b.bit_length()-1
   if add_ok(chosen,i) and pack(pool&adj[i],k-1,chosen|{C[i]}):return True
  return False
 def solve(opts,pool,chosen):
  nonlocal leaves,nodes
  nodes+=1
  if not opts:
   leaves+=1;return pack(pool&free,need-len(chosen),chosen)
  opts=[o&pool for o in opts];m=min(range(len(opts)),key=lambda j:opts[j].bit_count());o=opts[m];other=opts[:m]+opts[m+1:]
  while o:
   b=o&-o;o-=b;i=b.bit_length()-1
   if add_ok(chosen,i) and solve(other,pool&adj[i],chosen|{C[i]}):return True
  return False
 if len(options)>need:return 'base',n,len(options),0,[]
 ok=solve(options,(1<<n)-1,set())
 return 'pass' if ok else 'excluded',n,len(options),leaves,witness

if __name__=='__main__':
 target=dict(json.load(open('rank6-survivors.json')));counts=Counter()
 for p,G,(K,own,H,marks) in rows():
  if p not in target:continue
  for Y,anchors in target[p]:
   for a in anchors:
    o,n,slots,leaves,w=runfinish(K,own,H,marks,set(Y),a);counts[o]+=1
    print('FIN',p,','.join(map(str,Y)),a,o,n,slots,leaves,','.join(map(str,w)),flush=True)
 print('TOTAL',dict(counts))
