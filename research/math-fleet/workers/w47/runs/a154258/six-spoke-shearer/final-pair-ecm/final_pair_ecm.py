"""Five exact cyclotomic factorisations. No probabilistic primality oracle.
Run from hybrid-incidence replay workspace: python final_pair_ecm.py
The existing hybrid.py and verify_hybrid.py must be available on PYTHONPATH.
"""
from math import gcd,prod
from itertools import combinations
from collections import Counter
from pathlib import Path
import json
from fractions import Fraction

NODES = """2
3 2:1:2
5 2:2:2
7 3:1:2
11 5:1:2
13 3:1:2 2:2:2
17 2:4:3
23 11:1:2
29 7:1:2
31 5:1:2 3:1:3
41 5:1:2 2:3:3
43 7:1:2
53 13:1:2
59 29:1:2
61 5:1:2 3:1:2
71 7:1:2 5:1:2
73 3:2:2
83 41:1:2
101 5:2:2
103 17:1:2
109 3:3:3
157 13:1:2
193 3:1:2 2:6:5
433 3:3:3
599 23:1:2 13:1:2
683 31:1:3
733 61:1:2
1093 13:1:2 7:1:2
1237 103:1:2
1367 683:1:2
1931 193:1:2
1979 43:1:2 23:1:2
3911 23:1:2 17:1:2
4397 157:1:2
5153 23:1:3 7:1:2
7331 733:1:2
8447 103:1:2
15331 73:1:2 7:1:2
41011 1367:1:2
47497 1979:1:2
59467 53:1:2 17:1:2
114451 109:1:2 7:1:2
158761 7:2:2 5:1:2 3:4:3
259771 1237:1:2
503147 433:1:2 83:1:2
759953 47497:1:2
1139291 1931:1:2
1144511 114451:1:2
2007881 101:1:2 71:1:2
2233531 83:1:2 23:1:2
9514553 41011:1:2
15361663 15331:1:2
24619339 59467:1:2
39000001 13:1:2 5:6:2
57087319 9514553:1:2
65620829 4397:1:2 41:1:2
742945061 259771:1:2
90770837033 5153:1:2 3911:1:2
264488441717 742945061:1:2
296868007613 39000001:1:2
1194215681621 15361663:1:2
1836084445651 759953:1:2 59:1:2
75537396380833 1144511:1:2 1093:1:2
143236388738249 8447:1:2 7331:1:2
14566436439122059 264488441717:1:2
111331562323253269 57087319:1:2 503147:1:2
185273958316626089 65620829:1:2 101:1:2
1032512153239041931 1139291:1:2 158761:1:2
2337127044022973021 75537396380833:1:2
40197222522537856361 90770837033:1:2
3531495042124863863141 24619339:1:2 2007881:1:2
86763492873113753983483 14566436439122059:1:2
20379621866912041009285306878000998438281 86763492873113753983483:1:2
8567112840278893965438720953737489208042629 185273958316626089:1:2 296868007613:1:2"""
ROWS = [
 ((7,13),3,3,2,[1836084445651,1032512153239041931]),
 ((7,17),3,3,1,[20379621866912041009285306878000998438281]),
 ((13,17),1,4,2,[2337127044022973021,3531495042124863863141]),
 ((17,19),1,5,2,[111331562323253269,8567112840278893965438720953737489208042629]),
 ((13,23),1,6,5,[599,2233531,1194215681621,143236388738249,40197222522537856361])
]
def verify_nodes():
 done=set()
 for line in NODES.splitlines():
  p,*items=line.split();p=int(p);assert p not in done
  if p==2:assert not items
  else:
   assert p>2 and p%2
   entries=[tuple(map(int,t.split(':'))) for t in items];assert len({q for q,e,a in entries})==len(entries)
   F=1
   for q,e,a in entries:
    assert q in done and q<p and e>=1
    F*=q**e
    assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
   assert (p-1)%F==0 and F*F>p
  done.add(p)
 assert len(done)==74
 return done

def fib(n):
 if not n:return 0,1
 a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
 return (d,c+d) if n%2 else (c,d)
def luc(n):
 a,b=fib(n);return 2*b-a
def primitive(S,m):
 n=d=1
 for j in range(len(S)+1):
  for T in combinations(S,j):
   if (len(S)-j)%2:d*=luc(m*prod(T))
   else:n*=luc(m*prod(T))
 q,r=divmod(n,d);assert not r;return q

def verify_factors():
 done=verify_nodes()
 for S,m,old,new,P in ROWS:
  n=primitive(S,m)
  if m==3:n,r=divmod(n,primitive(S,1));assert not r
  assert len(set(P))==len(P) and set(P)<=done and prod(P)==n
  h=2*m*prod(S);assert sum(p%h==1 and p%5 in (1,4) for p in P)==new<old
 print('74 Pocklington nodes, five exact quotient factorisations verified',flush=True)

def maxima(A,B,T,p):
 a=Counter((x+y)%p for x in A for y in T);b=Counter((x+y)%p for x in B for y in T)
 return [max(a.values()),max(b.values()),max((a+b).values())]

def patch_hybrid(h):
 verify_factors()
 added=0
 for S,m,old,new,P in ROWS:
  s=frozenset(S);i=int(m==3);caps=list(h.R[s]);assert caps[i]==old;caps[i]=new;h.R[s]=tuple(caps)
  prior=h.J.setdefault(S,[]);known={r[0] for r in prior};D=prod(S)
  for p in P:
   if p in known:continue
   assert p%(2*m*D)==1 and p%5 in (1,4)
   f=[0,1]
   for _ in range(6*D):f.append((f[-1]+f[-2])%p)
   assert f[2*m*D:2*m*D+2]==[0,1] and all(f[2*m*D//q:2*m*D//q+2]!=[0,1] for q in S) and (m==1 or f[2*D:2*D+2]!=[0,1])
   A=f[2:6*D:6];B=f[4:6*D:6];whole=[];part={str(q):[] for q in S}
   for b in range(6):
    T=[(t,f[t]**2%p) for t in range(b,6*D,6)]
    whole.append(maxima(A,B,[x for _,x in T],p))
    for q in S:
     fixed=D//q;groups=[[] for _ in range(fixed)]
     for t,x in T:groups[t%fixed].append(x)
     assert all(len(g)==q for g in groups)
     part[str(q)].append(list(map(max,zip(*(maxima(A,B,g,p) for g in groups)))))
   prior.append([p,m,whole,part]);added+=1
 assert added==10
 print('ten exact new prime incidence rows',flush=True)

TARGET=[
 (0,(13,17,19,23,29,31),(31,),18,'667139/383246861'),
 (1,(7,13,17,19,23,29),(),19,'466065/37026136'),
 (1,(7,13,17,23,29,31),(),19,'32593/7551383'),
 (1,(13,17,19,23,29,31),(31,),19,'803555/2616174353')
]
def main():
 import hybrid as h
 patch_hybrid(h)
 from verify_hybrid import verify
 out=[];n=0
 for p,u,F,k,expect in TARGET:
  row=h.solve(p,u,F,k)
  assert Fraction(row['minimum'])==Fraction(expect)>0,(row['minimum'],expect)
  n+=verify(row);out.append(row)
 assert n==78
 print('78 loss rows, 2555904 allocation endpoints in each of two implementations',flush=True)
 Path('positive_final.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':
 import sys
 if '--factors-only' in sys.argv:verify_factors()
 else:main()
