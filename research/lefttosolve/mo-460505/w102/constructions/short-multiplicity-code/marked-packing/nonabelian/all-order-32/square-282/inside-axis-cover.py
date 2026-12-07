"""Enumerate the complete ordinary-fibre choice in H/z and all possible H line owners."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from functools import lru_cache
import runpy,sys
lib=runpy.run_path('inside-pivot-axes.py')
sec=lib['sec'];can=lib['canon'];span=lib['span']
rays=tuple(i for i in range(1,729)if can[i]==i)
@lru_cache(None)
def pencil(z):
 g={v:min(v,*sec(z,v))for v in rays if v!=z}
 ax=sorted(set(g.values()));index={p:i for i,p in enumerate(ax)}
 a={p:index[k]for p,k in g.items()};quot=[];alllines=[]
 for s,t in combinations(rays,2):
  u,v=sec(s,t)
  if t>=min(u,v):continue
  line=(s,t,u,v)
  if z in line:continue
  key=tuple(sorted(a[v]for v in line))
  alllines.append((line,key));quot.append(key)
 assert len(set(quot))==1210 and len(a)==363
 return a,alllines,sorted(set(quot))
def analyse(line):
 v=list(map(int,line.split()));src,orb,z,n=v[:4];K=v[4:4+n];pos=4+n
 H=v[pos:pos+4];pos+=4;qs=v[pos];pos+=1
 Q=[tuple(v[pos+4*i:pos+4*i+4])for i in range(qs)];pos+=4*qs
 miss=v[pos:];assert len(miss)==4 and len(K)-15+5-len(Q)==2
 a,lines,quot=pencil(z)
 used=set();marks=set(K);own=[];degree=[(12 if i in H else 3 if i<15 else 9)for i in range(n)]
 for q in Q:
  P=span(*(K[i]for i in q[:3]));s={K[j]for j in q};assert s<=P and not (P-s)&used
  used|=P-s
  for i in q:degree[i]-=1
 for j,h in enumerate(H):
  for u in range(n):
   if u==h or miss[j]==u or any({h,u}<=set(q)for q in Q):continue
   if u in H and H.index(u)<j:continue
   p=set(sec(K[h],K[u]));assert not p&used;used|=p;own.append((h,u));degree[h]-=1;degree[u]-=1
 assert min(degree)>=0
 ordinary={a[v]for v in used};short={a[v]for v in marks};assert not ordinary&short
 avail=set(range(121))-ordinary-short;delta=78-len(ordinary);assert 0<=delta<=len(avail)
 bypoint={p:0 for p in rays};buckets={};quads_owned=[set(q)for q in Q];taken={tuple(sorted(pair))for pair in own}
 for q in Q:taken.update(tuple(sorted(e))for e in combinations(q,2))
 ki={x:i for i,x in enumerate(K)};line_data=[]
 for L,ax in lines:
  if any(p in used for p in L):continue
  m=[ki[x]for x in L if x in ki]
  if any(degree[i]==0 for i in m):continue
  if len(m)>2:raise ValueError('positive H marks fail cap test')
  if len(m)==2 and (any(i in H for i in m) or tuple(sorted(m))in taken):continue
  O={p for p in L if p not in ki};oa={a[p]for p in O}
  if oa&short or len(oa-ordinary)>delta:continue
  A=tuple(sorted(oa-ordinary));ident=len(line_data);bit=1<<ident
  buckets[A]=buckets.get(A,0)|bit;line_data.append((tuple(O),tuple(m)))
  for p in L:bypoint[p]|=bit
 # Two distinct quotient lines must both lie in the pivot-owned axes and be disjoint.
 # Their full preimages are projective planes through z. Any two H positive marks
 # on one of them must not already be a nonpivot host pair. At most three H marks fit.
 axmarks={a[x]:i for i,x in enumerate(K)}
 possible=[]
 for q in quot:
  if set(q)&ordinary:continue
  on=[axmarks[i]for i in q if i in axmarks]
  if len(on)>3 or any(tuple(sorted(e)) in taken for e in combinations(on,2)):continue
  possible.append(set(q))
 pivotpairs={tuple(sorted(x|y))for x,y in combinations(possible,2)if not x&y}
 # For every required ordinary point there must be an eligible H line.
 original={p for p in rays if p!=z and a[p]in ordinary and p not in used}
 axespoints={ax:tuple(p for p in rays if p!=z and a[p]==ax)for ax in avail}
 counts=[0]*4
 for choice in combinations(sorted(avail),delta):
  counts[0]+=1
  C=set(choice)
  if not any(C.isdisjoint(pair)for pair in pivotpairs):continue
  counts[1]+=1;allowed=0
  for nset in range(len(choice)+1):
   for sub in combinations(choice,nset):allowed|=buckets.get(sub,0)
  must=original.union(*(axespoints[u]for u in choice))
  if any(not bypoint[p]&allowed for p in must):continue
  if any((bypoint[K[i]]&allowed).bit_count()<d for i,d in enumerate(degree)):continue
  counts[2]+=1
  if len(sys.argv)>1 and sys.argv[1]=='domains':continue
  # A distinct line is used once; every ordinary point has exactly one owner.
  # Mark degrees are bounded capacities as well as final equalities.
  def dfs(allowed,must,req):
   if not must:return not any(req)
   col=min((bypoint[p]&allowed for p in must),key=int.bit_count)
   if not col:return False
   for i,v in enumerate(req):
    if v and (bypoint[K[i]]&allowed).bit_count()<v:return False
   while col:
    bit=col&-col;col^=bit;o,m=line_data[bit.bit_length()-1];nextset=allowed;rd=req.copy()
    for p in o:nextset&=~bypoint[p]
    for i in m:
     rd[i]-=1
     if rd[i]==0:nextset&=~bypoint[K[i]]
    if dfs(nextset,must.difference(o),rd):return True
   return False
  if dfs(allowed,must,degree):counts[3]+=1
 return [src,z,len(ordinary),len(avail),delta,*counts]
if __name__=='__main__':
 for i,s in enumerate(Path('inside-states.tsv').read_text().splitlines()):
  print(i,*analyse(s),flush=True)
