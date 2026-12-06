import itertools as it,json,collections
F=['1112121','1112212','1121112','1121221','1211111','1211222','1222122','1222211']; a=[1,2,1,2,2,1,2,1]
def norm(v):
 v=tuple(x%3 for x in v); k=next((x for x in v if x),0);return tuple(k*x%3 for x in v)
def plus(v,w,k):return norm(x+k*y for x,y in zip(v,w))
def im(v):return norm(t*sum(int(c)*x for c,x in zip(f,v)) for f,t in zip(F,a))
R=[im(v) for v in [[int(i==j) for i in range(7)] for j in range(7)]+json.load(open('graph14-4.json'))[3][1]]; Rset=set(R)
Rpair=list(it.combinations(range(14),2)); Qpair=list(it.combinations(range(4),2))
sec=lambda p,q:{plus(p,q,k) for k in (1,2)}
E={p:ij for ij in Rpair for p in sec(R[ij[0]],R[ij[1]])};assert len(E)==182
P={norm(v) for v in it.product(range(3),repeat=8) if sum(v)%3==0 and any(v)};X=P-Rset-set(E);Qall=[]
# Enumerate root-generated planes via partitions into clique blocks, independent of root triple span enumeration.
def blocks(remaining,sizes):
 if not sizes:yield ();return
 for J in it.combinations(remaining,sizes[0]):
  for tail in blocks(tuple(i for i in remaining if i not in J),sizes[1:]):yield tuple(sorted((J,)+tail))
Us={}
for sizes in [(4,),(3,2),(2,2,2)]:
 for B in set(blocks(tuple(range(8)),sizes)):
  used=set().union(*map(set,B)); U=frozenset(v for v in P if all(v[i]==0 for i in range(8) if i not in used) and all(sum(v[i] for i in J)%3==0 for J in B));assert len(U)==13
  Us[U]=B
assert len(Us)==1050
for U,B in Us.items():
 for q in it.combinations(sorted(U&X),4):
  if any(plus(v,w,k) in q for v,w in it.combinations(q,2) for k in (1,2)):continue
  Qall.append(q)
print("Q COUNT",len(Qall))
from functools import lru_cache
@lru_cache(None)
def mvc(edges):
 if not edges:return 0
 degree=collections.Counter(x for e in edges for x in e);u=max(degree,key=degree.get);ne={v if u==w else w for w,v in edges if u in (w,v)}
 return min(1+mvc(tuple(e for e in edges if u not in e)),len(ne)+mvc(tuple(e for e in edges if not set(e)&ne)))
hist=collections.Counter();records=[]
for q in Qall:
 U={norm(sum(c*x for c,x in zip(cs,vs)) for vs in zip(*q[:3])) for cs in it.product(range(3),repeat=3) if any(cs)};U.discard((0,)*8)
 Qsec=collections.defaultdict(list)
 for i,j in Qpair:
  for p in sec(q[i],q[j]):Qsec[p].append((i,j))
 edges=set(); quad=0
 for p in U&E.keys():
  r,s=E[p]
  for i,j in Qsec[p]:
   quad+=1
   edges.add(tuple(sorted((14*i+r,14*j+s))));edges.add(tuple(sorted((14*i+s,14*j+r))))
 vals=[]
 for mask in range(16):
  e=tuple(sorted(e for e in edges if all(mask>>(x//14)&1 for x in e)))
  vals.append(mvc(e))
 hist[len(U&E.keys()),quad,tuple(sorted(vals[mask] for mask in range(16) if mask.bit_count()==2)),tuple(sorted(vals[mask] for mask in range(16) if mask.bit_count()==3)),vals[15]]+=1
 records.append(dict(q=q,secants=len(U&E.keys()),quadrangles=quad,edges=sorted(edges),mvc=vals,roots=sum(v.count(0)==6 for v in U),scores=sorted(p.count(0) for p in q)))
print('HIST',sorted(hist.items()));json.dump(records,open('qmissing-roots.json','w'));print('COARSE',sorted(collections.Counter((r['roots'],r['secants'],r['mvc'][15]) for r in records).items()))
