"""Construct cube grids from multiplicative slope coincidences on a common Fermat cubic."""
from fractions import Fraction as F
from itertools import combinations,product
from math import gcd
from collections import defaultdict,Counter
from functools import lru_cache
from pathlib import Path
import argparse, sympy as sy

def add(P,Q):
 if P is None:return Q
 if Q is None:return P
 x,y=P; z,w=Q
 if x==z:
  if y==-w:return None
  m=3*x*x/(2*y)
 else:m=(w-y)/(z-x)
 h=m*m-x-z
 return h,m*(x-h)-y

def small_mult(P,k):
 a=None
 while k:
  if k&1:a=add(a,P)
  P=add(P,P);k//=2
 return a

def cubeclass(q):
 r=c=1
 for p,e in sy.factorint(abs(q)).items():r*=p**(e%3);c*=p**(e//3)
 return r if q>0 else -r,c

def seedsets(H):
 S=defaultdict(set)
 for a in range(1,H+1):
  for b in range(-a+1,a):
   if not b or gcd(a,b)!=1:continue
   D,c=cubeclass(a**3+b**3)
   if D in [1,2]:continue
   P=F(12*D*c,a+b), F(36*D*(a-b),a+b)
   assert P[1]**2==P[0]**3-432*D**2
   S[D].add(P)
 return S

def verts(P,D):
 if P is None:return None
 n=36*D
 if P[1] in (n,-n):return None
 return (n+P[1])/(n-P[1])

def size(P):
 if P is None:return 0
 return max(x.numerator.bit_length()+x.denominator.bit_length() for x in P)

def candidates(S,D,bits,r,m):
 pts=[None];gens=[]
 for P in sorted(S,key=size):
  if P in pts or (P[0],-P[1]) in pts:continue
  gens.append(P)
  if len(gens)>=r:break
  pts=list(set(add(x,small_mult(P,k)) for x in pts for k in range(3)))
 def rec(P,j):
  if j==len(gens):
   t=verts(P,D)
   if t is not None:yield t
   return
  Q=gens[j]
  for k in range(-m,m+1):
   if P is None and k<0:continue
   x,y=Q
   R=add(P,small_mult((x,y if k>=0 else -y),abs(k)))
   if size(R)<=bits:yield from rec(R,j+1)
 base={verts(P,D) for P in S}|set(rec(None,0))
 return {v for t in base if t is not None for v in [t,1/t]}

def find(R,D):
 mult=defaultdict(list)
 for r,s in combinations(sorted(R),2):
  k=r*s
  if k!=1:mult[k].append((r,s))
 for r in R:
  if r*r!=1:mult[r*r].append((r,r))
 shared={k:set(z for x in reps for z in x) for k,reps in mult.items() if len(reps)>1}
 for g,h in combinations(sorted(shared),2):
  S=shared[g]&shared[h]
  for B in combinations(S,3):
   A=[F(1),g,h]
   roots=[(a**3+b**3)/D for a in A for b in B]
   if len(set(roots))<9 or any(x==0 for x in roots):continue
   rr=[]
   for a in roots:
    n,on=sy.integer_nthroot(abs(a.numerator),3);b,od=sy.integer_nthroot(a.denominator,3)
    if not (on and od):raise AssertionError
    rr.append(F(n if a>0 else -n,b))
   print('GRID',D,A,B,rr,'positive',min(rr)>0 or max(rr)<0,flush=True)
 return len(shared),len(mult)
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('H',type=int);ap.add_argument('bits',type=int);ap.add_argument('r',type=int);ap.add_argument('m',type=int);ap.add_argument('minseeds',type=int);args=ap.parse_args()
 cls=seedsets(args.H);stats=Counter()
 for D,S in sorted(cls.items(),key=lambda kv:-len(kv[1])):
  if len(S)<args.minseeds:continue
  R=candidates(S,D,args.bits,args.r,args.m)
  coll,mult=find(R,D)
  stats['classes']+=1;stats['slopes']+=len(R);stats['distinct_products']+=mult
  if coll:print('collisions',D,len(R),coll,flush=True);stats['classes_w_collision']+=1
 print('stats',stats,flush=True)
