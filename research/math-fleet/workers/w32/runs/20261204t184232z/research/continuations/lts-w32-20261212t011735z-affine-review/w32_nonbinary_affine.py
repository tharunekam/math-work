"""Exact actual mixed-distance enumeration and local row signature decoding.
No sampling; the signature is a complete symbolic rational-function invariant.
"""
from itertools import product
from math import prod,lcm,gcd,isqrt
from fractions import Fraction
from collections import Counter, defaultdict
import json

CASES=[
 ([0,1,2],[5,17,29],[2,3,3]),
 ([0,1,2,3,4],[53,113,173,233,293],[3,3,3,3,3]),
 ([0,2,3,4,6],[281,401,461,521,641],[3,3,3,3,3]),
 ([0,1,3,4,6,7],[461,521,641,701,821,881],[3,2,3,2,3,2]),
 ([0,2,3,4,5,6,8],[5009,5849,6269,6689,7109,7529,8369],[3,2,3,2,3,2,3]),
]

def mul(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b): c[i+j]+=x*y
 return c

def dot(u,v): return u[0]*v[0]+u[1]*v[1]
def run(offsets,ps,sizes):
 g=len(ps); Q=prod(ps); ws=[Q//p for p in ps]; t=(ps[1]-ps[0])//(offsets[1]-offsets[0]); assert all(p==ps[0]+a*t for p,a in zip(ps,offsets))
 assert all(gcd(p,q)==1 for i,p in enumerate(ps) for q in ps[i+1:])
 local=[[(a-b,a+b-(2*s-3)) for a in range(s) for b in range(s)] for s in sizes]
 normsets=[{dot(v,v) for v in row} for row in local]; assert all(max(ns)-min(ns)<p for ns,p in zip(normsets,ps))
 ls=[lcm(*(abs(a-b) for b in offsets if a!=b)) for a in offsets]
 ker=[[0 if i==j else ls[i]//(b-a) for j,b in enumerate(offsets)] for i,a in enumerate(offsets)]
 # Sharper integer dot span than the Euclidean upper bound; row triangle inequality.
 span=[sum(abs(ker[i][j])*(max(dots)-min(dots)) for j in range(g) if i!=j for dots in [[dot(u,v) for u in local[i] for v in local[j]]]) for i in range(g)]
 caps=[s//p+1 for s,p in zip(span,ps)]; budget=min(prod(c for i,c in enumerate(caps) if i!=j) for j in range(g))
 def sig(vs): return tuple(dot(u,u) for u in vs)+tuple(sum(ker[i][j]*dot(u,v) for j,v in enumerate(vs)) for i,u in enumerate(vs))
 def pt(bits,color): return (sum(w*b for w,b in zip(ws,bits)),sum(w*(b if color==0 else 2*s-3-b) for w,b,s in zip(ws,bits,sizes)))
 words=list(product(*(range(s) for s in sizes)));A=[pt(b,0) for b in words];B=[pt(b,1) for b in words];n=prod(sizes);assert len(set(A))==len(set(B))==n and set(A).isdisjoint(B)
 # Separate direct endpoint loop and local displacement loop.
 actual=Counter((x-u)**2+(y-v)**2 for x,y in A for u,v in B)
 by_sig={};by_dist=defaultdict(set);second=Counter()
 # For g <= 5 check every signature against polynomial multiplication; for g >=6
 # avoid duplicating large polynomial tables and verify via the exact rational proof.
 wp=[]
 for i in range(g):
  c=[1]
  for j,a in enumerate(offsets):
   if j!=i:c=mul(c,[a,1])
  wp.append(c)
 polys={};polysig={}
 for vs in product(*local):
  s=sig(vs);x=sum(w*u[0] for w,u in zip(ws,vs));y=sum(w*u[1] for w,u in zip(ws,vs));d=x*x+y*y;second[d]+=1
  assert by_sig.setdefault(s,d)==d;by_dist[d].add(s)
  if g<=5:
   xx=[sum(w[k]*u[0] for w,u in zip(wp,vs)) for k in range(g)]; yy=[sum(w[k]*u[1] for w,u in zip(wp,vs)) for k in range(g)];poly=tuple(a+b for a,b in zip(mul(xx,xx),mul(yy,yy)))
   assert polys.setdefault(s,poly)==poly and polysig.setdefault(poly,s)==s
 assert second==actual
 for d,ss in by_dist.items():
  assert len(ss)<=budget
  # Actual equality implies common local squared norms and residue classes.
  assert len({(s[:g],tuple(x%p for x,p in zip(s[g:],ps))) for s in ss})==1
  assert all(sum(Fraction(v,l) for v,l in zip(s[g:],ls))==0 for s in ss)
 return dict(offsets=offsets,primes=ps,sizes=sizes,n=n,edges=n*n,actual_palette=len(actual),symbolic_palette=len(by_sig),max_actual_fiber=max(actual.values()),max_symbolic_classes_per_actual=max(map(len,by_dist.values())),row_denominators=ls,row_signature_spans=span,row_caps=caps,budget=budget,primitive_spectrum=gcd(*actual)==1,polynomial_replay=g<=5)

if __name__=='__main__': print(json.dumps([run(*x) for x in CASES],indent=2))
