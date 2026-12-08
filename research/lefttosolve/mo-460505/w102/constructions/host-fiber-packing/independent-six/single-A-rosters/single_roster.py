from connected import *

def scan(K,own,H,marks,Y,p):
 F=K|Y|set().union(*marks.values());U=set().union(*H.values())
 if not cap(F|{p}) or any(len(F&h)>4 for h in H.values()):return 'base',0,0,[]
 P0={v for x in F for v in sec(p,x)};O={}
 for a in A:
  for x in F-{a}:
   for q in sec(a,x):O.setdefault(q,set()).add((a,x))
 E=set(O)
 if E&F or P0&(U|E|F):return 'base',0,0,[]
 # Necessary candidate short domain, allowing missing pair hosts (relaxed).
 C=set()
 for t in P7:
  if t in F|{p}|P0|E or any((F|{p}).intersection(sec(t,x)) for x in F|{p}):continue
  if any(t in h and len(F&h)==4 for h in H.values()):continue
  at=set(sec(p,t))
  if at&(U|E|F):continue
  ok=True
  for a in A:
   for q in sec(a,t):
    if q in F|P0|{p}|at:ok=False;break
    if any(q in h and not {a,t}<=h for h in H.values()):ok=False;break
    for b,x in O.get(q,()):
     if a==b:ok=False;break
     e=tuple(sorted((A.index(a),A.index(b))))
     if e in H and not {t,x}<=H[e]:ok=False;break
    if not ok:break
   if not ok:break
  if ok:C.add(t)
 S=F|C;Kp=F|{p};counts=[]
 @lru_cache(None)
 def valid(h,a):
  if len(h)!=13 or h&set(A)!={a} or p in h or h&P0:return False
  # Intersection with each fixed pair host must be at most one point, and that point short.
  inter=set();
  for g in H.values():
   j=h&g
   if len(j)>1:return False
   inter|=j
  required=(h&F)|inter
  for q in h:
   for u,x in O.get(q,()):required|={u,x}
  if not required<=h&S or len(required)>4:return False
  for r in combinations(sorted((h&S)-required),4-len(required)):
   roster=required|set(r)
   if not cap(roster):continue
   # Each selected new short has anchor secants outside h; its A-secants inside h can only belong to a.
   if any(set(sec(p,t))&h or any(b!=a and set(sec(b,t))&h for b in A) for t in roster& C):continue
   # For all selected shorts, every A-secant endpoint in a fixed pair host needs both shorts there.
   # Individual candidate checks already enforce this.
   return True
  return False
 for ai,a in enumerate(A):
  if any(e not in H for e in D if ai in e):continue
  # x cannot use a pair host; its common residual host with a must be single-A.
  for x in sorted(F-set(A)):
   if any({a,x}<=h for h in H.values()):continue
   hs={plane(a,x,z) for z in S-{a,x}};n=int(any(valid(h,a) for h in hs))
   counts.append([a,x,n])
   if n==0:return 'empty',len(C),len(counts),counts
 return 'pass',len(C),len(counts),counts
if __name__=='__main__':
 ct=Counter();res=[]
 for ri,row in enumerate(json.load(open('connected.json'))):
  import os
  if ri%int(os.environ.get("SHARDS","1"))!=int(os.environ.get("SHARD","0")):continue
  S=row['matchings'];L={int(i):v for i,v in row['L'].items()};K,own,H,marks=model(L,{e:[i for i in S if e in M[i]] for e in D})
  for Y,ps in row['factors']:
   for p in ps:
    a=scan(K,own,H,marks,set(Y),p);ct[a[0]]+=1;res.append([ri,Y,p,a]);print('ROW',ri,Y,p,*a[:3],a[3][-1:] if a[0]=='empty' else '',flush=True)
  print('PROGRESS',ri,dict(ct),flush=True)
 print('TOTAL',dict(ct),flush=True);open('single-results-'+os.environ.get('SHARD','0')+'.json','w').write(json.dumps(res))
