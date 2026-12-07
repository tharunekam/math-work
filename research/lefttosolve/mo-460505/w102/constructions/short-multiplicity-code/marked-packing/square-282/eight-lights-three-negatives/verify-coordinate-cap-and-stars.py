"""Independently reconstruct the original projective quadrangles and all short-cap secants."""
from itertools import product,combinations
import json,sys,hashlib
from pathlib import Path
def vec(x):return [(x//(3**j))%3 for j in range(7)]
def canon(xs):return min(sum(v%3*3**j for j,v in enumerate(xs)),sum((-v)%3*3**j for j,v in enumerate(xs)))
def third(a,b):
 x,y=vec(a),vec(b);return {canon([t+u for t,u in zip(x,y)]),canon([t-u for t,u in zip(x,y)])}
def pgspan(pts):
 xs=list(map(vec,pts));return {canon([sum(t*u for t,u in zip(s,col)) for col in zip(*xs)]) for s in product(range(3),repeat=len(xs))}-{0}
def check(path):
 r=json.load(open(path));cap=set(r['short_cap']);z=r['pivot'];p=r['nonpivot_marks'];w=r['weights'];pos=set(p+[z]);h=p[:4]
 assert len(cap)==len(r['short_cap']) and len(pos)==len(p)+1 and pos<=cap
 assert all(canon(vec(a))==a and a for a in cap)
 assert all(not third(a,b)&cap for a,b in combinations(cap,2))
 # Signed covariance in its physical seven coordinates.
 assert all(sum(v*vec(a)[i]*vec(a)[j] for a,v in zip(p,w))%3==0 for i in range(7) for j in range(7))
 B=list(map(set,r['known_nonpivot_quadrangles']));H=[pgspan(b) for b in B]
 assert all(len(hh)==13 and hh&cap==b and b<=pos and z not in b and len(b)==4 for hh,b in zip(H,B))
 T={int(p):set(q) for p,q in r['filled_pivot_quadrangles'].items()};U=list(map(set,r['all_pivot_ambient_planes']))
 assert len(U)==len(p) and len(T)+r['partial_pivot_planes']==len(p)
 for a,u in zip(p,U):
  assert u&pos=={a,z} and len(u)==13
  v=min(u-{a,z}-third(a,z));assert pgspan([a,z,v])==u
  assert u&cap==T.get(a,{z,a})
  if a in T:assert len(T[a])==4
 total=H+U
 assert all((h&d)<=pos and len(h&d)<=1 for h,d in combinations(total,2))
 assert all(sum(a in b for b in B)+sum(1 for x in h if x!=a and not any({x,a}<=b for b in B))<=3*degree for a,degree in zip(p,w))
 # Every future compulsory maximum-to-mark plane has these two secant points ordinary.
 anon={};completed={t for d,b in zip(H,B) for t in d-b}
 for x in h:
  for a in p:
   if x==a or any({x,a}<=b for b in B):continue
   for t in third(x,a):
    assert t not in cap and t not in completed and all(t not in u for u in U)
    assert anon.setdefault(t,x)==x
 if T:
  assert len(cap)==len(pos)+2*len(T)
 assert r['total_fully_marked_planes']==len(T)+len(B)
 return dict(file=path,sha256=hashlib.sha256(Path(path).read_bytes()).hexdigest(),short_cap=len(cap),positive_nonpivot=len(p),known_nonpivot_hosts=len(B),fully_marked_pivot_hosts=len(T),additional_unfilled_pivot_hosts=len(U)-len(T),distinct_host_coordinates=len(set.union(*total)),required_additional_secant_points=len(anon),pairs_of_short_rays=len(cap)*(len(cap)-1)//2)
if __name__=='__main__':print(json.dumps([check(p) for p in sys.argv[1:]],separators=(',',':')))
