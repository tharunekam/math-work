from fractions import Fraction as F
from itertools import combinations
from math import lcm,gcd
from sympy import factorint
L=[]
for l in open('rank2000.txt'):
 k,n,*r=map(int,l.split());P=[(F(a,c),F(b,c))for a,b,c in zip(r[::3],r[1::3],r[2::3])];
 for T in combinations(P,3):
  T=sorted(T);D=lcm(*(v.denominator for ab in T for v in ab));a,b,c=(int(ab[0]*D)**3 for ab in T);p=b-a;q=c-a;g=gcd(p,q);w=1
  for f,e in factorint(g).items():w*=int(f)**(e//3)
  p//=w**3;q//=w**3;roots=tuple(tuple(v*D/w for v in ab)for ab in T);L.append((max(p,q),p,q,roots))
seen=set()
for val,p,q,r in sorted(L):
 if(p,q)in seen:continue
 seen.add((p,q));print(p,q,r)
 if len(seen)>=10:break
