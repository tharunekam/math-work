# Independent coordinate replay of the committed BigInt-generated masks.
# Python 3 standard library. Run beside cross-angle-reflection.json.
from math import gcd
from itertools import product
from collections import defaultdict,Counter
import json
from pathlib import Path
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def gp(xs):
 a=(1,0)
 for b in xs:a=mul(a,b)
 return a
def norm(a):return a[0]*a[0]+a[1]*a[1]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def conj(a):return a[0],-a[1]
def main():
 rows=json.loads(Path(__file__).with_name("cross-angle-reflection.json").read_text())["results"]
 counts=Counter()
 for c in rows:
  U=[gp(w) for w in product(*[(tuple(f),conj(f)) for f in c["factors"]])];Q=int(c["Q"]);T=int(c["T"]);q=1+T*T;W=Q*q;s=c["s"];n=c["n"];m=len(U)
  assert all(norm(u)==Q for u in U)
  def A(h,x):
   a,b=U[h];return q*(a*x-b*q),q*(b*x+a*q)
  def B(h,y,sg):
   a,b=U[h];d=(q-2)*y;e=q*q+sg*2*T*y
   return a*d-b*e,b*d+a*e
  X=[[int(x) for x in xs] for xs in c["scalarsA"]]
  P=[A(h,x) for h,xs in enumerate(X) for x in xs];corner=gp([conj(U[0]),conj(U[0]),(1,-T),(1,-T)]);P.append(corner)
  def membership(p):
   return [(h,sg) for h in range(m) for sg in [-1,1] if det(sub(p,mul(U[h],(0,q*q))),mul(U[h],(q-2,sg*2*T)))==0]
  for name,kname,rname,crossname in [("scalarsB","K","radiusSquared","crossAngleLabels"),("controlScalarsB","controlK","controlRadiusSquared","controlCrossAngleLabels")]:
   Y=[[tuple(map(int,v)) for v in ys] for ys in c[name]]
   R=[B(h,y,sg) for h,ys in enumerate(Y) for y,sg in ys]+[(-corner[0],corner[1])]
   assert len(set(P+R))==2*n
   assert max(map(norm,P+R))==int(c[rname])<W**4
   K=set();G=0;bins=defaultdict(set)
   for i,a in enumerate(P):
    for j,b in enumerate(R):
     L=norm(a)+norm(b)-2*dot(a,b);assert L>0;K.add(L);G=gcd(G,L);counts["mixed_pairs"]+=1
     if i<n-1 and j<n-1:
      assert L%W==0 and gcd(L//W,W)==1;counts["core_checks"]+=1;bins[L].add(dot(U[i//s],U[j//s]))
   assert G==1 and len(K)==c[kname] and sum(len(v)>1 for v in bins.values())==c[crossname]
   if name=="scalarsB":
    pairset=set();labels=set();pins=set()
    for h,a,b in c["witness"]:
     a,b=tuple(map(int,a)),tuple(map(int,b));u,v=B(*a),B(*b)
     assert u!=v and u in R and v in R
     assert dot(U[h],U[a[0]])!=dot(U[h],U[b[0]])
     if c["mode"]=="unique-nonlocal":assert a[0]!=h and b[0]!=h and membership(u)==[(a[0],a[2])] and membership(v)==[(b[0],b[2])]
     for x in X[h]:
      p=A(h,x);L=norm(sub(p,u));assert L==norm(sub(p,v)) and len(bins[L])>1
      pairset.add((p,tuple(sorted((u,v)))));labels.add(L);pins.add(p)
    assert len(pairset)==c["witnessPairs"] and len(labels)==c["witnessLabels"] and len(pins)==c["pins"]
    counts["witness_pairs"]+=len(pairset)
    if c["mode"]=="unique-nonlocal":counts["unique_nonlocal_witness_pairs"]+=len(pairset)
  counts["cases"]+=1
 print(json.dumps(counts,sort_keys=True,indent=2))
if __name__=="__main__":main()
