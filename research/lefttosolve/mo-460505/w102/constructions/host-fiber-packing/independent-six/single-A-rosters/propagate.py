from connected import *
import os

def prop(K,own,H,marks,Y,p):
 F=K|Y|set().union(*marks.values());U=set().union(*H.values());Fp=F|{p}
 P0={v for x in F for v in sec(p,x)};O={}
 for a in A:
  for x in F-{a}:
   for q in sec(a,x):O.setdefault(q,set()).add((a,x))
 E=set(O);C=set()
 for t in P7:
  if t in Fp|P0|E or any(Fp.intersection(sec(t,x)) for x in Fp):continue
  if any(t in h and len(F&h)==4 for h in H.values()):continue
  at=set(sec(p,t))
  if at&(U|E|F):continue
  ok=True
  for a in A:
   for q in sec(a,t):
    if q in Fp|P0|at or any(q in h and not {a,t}<=h for h in H.values()):ok=False;break
    for b,x in O.get(q,()):
     if a==b:ok=False;break
     e=tuple(sorted((A.index(a),A.index(b))))
     if e in H and not {t,x}<=H[e]:ok=False;break
    if not ok:break
   if not ok:break
  if ok:C.add(t)
 S=F|C;R={};out={};init=len(C)
 for ai,a in enumerate(A):
  if any(e not in H for e in D if ai in e):continue
  X=S-set(A)-set().union(*(h for e,h in H.items() if ai in e));out[a]=X
  # Only points outside the pair hosts of a can occur in its single-A rosters.
  planes={plane(a,x,z) for x,z in combinations(X,2)};rr=set()
  for h in planes:
   if len(h)!=13 or h&set(A)!={a} or p in h or h&P0:continue
   inter=set();good=True
   for g in H.values():
    j=h&g
    if len(j)>1:good=False;break
    inter|=j
   if not good:continue
   required=(h&F)|inter|{v for q in h for pair in O.get(q,()) for v in pair}
   if not required<=h&S or len(required)>4:continue
   for extra in combinations(sorted((h&S)-required),4-len(required)):
    r=required|set(extra)
    if not cap(r) or not r-{a}<=X or a not in r:continue
    if any(set(sec(p,t))&h or any(b!=a and set(sec(b,t))&h for b in A) for t in r&C):continue
    rr.add(tuple(sorted(r-{a})))
  R[a]=rr
 n0=sum(map(len,R.values()));rounds=0
 while True:
  rounds+=1;S=F|C;new=set(C)
  for a,rr in R.items():
   live={r for r in rr if set(r)<=S};support={x for r in live for x in r};R[a]=live
   if (out[a]&F)-support:return 'known',init,n0,rounds,len(C)
   if len(support)<21:return 'capacity',init,n0,rounds,len(C)
   new-=(out[a]&C)-support
  if new==C:break
  C=new
  if len(F|C)<37:return 'total',init,n0,rounds,len(C)
  if any(len((F|C)&h)<4 for h in H.values()):return 'pair',init,n0,rounds,len(C)
 return 'pass',init,n0,rounds,len(C)
if __name__=='__main__':
 target={(int(q[0]),tuple(map(int,q[1:8])),int(q[8])) for l in open('single-replay.log') if (q:=l.split())[9]=='pass'}
 ct=Counter()
 for ri,row in enumerate(json.load(open('connected.json'))):
  if ri%int(os.environ.get('SHARDS','1'))!=int(os.environ.get('SHARD','0')):continue
  S=row['matchings'];L={int(i):v for i,v in row['L'].items()};K,own,H,marks=model(L,{e:[i for i in S if e in M[i]] for e in D})
  for Y,ps in row['factors']:
   for p in ps:
    if (ri,tuple(Y),p) not in target:continue
    ans=prop(K,own,H,marks,set(Y),p);ct[ans[0]]+=1;print(ri,*Y,p,*ans,flush=True)
 print('TOTAL',dict(ct),flush=True)
