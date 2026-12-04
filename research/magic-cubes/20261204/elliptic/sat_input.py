from fractions import Fraction as Q
from math import lcm
from itertools import chain
import re

def line(name,a,b,pts):
 rec=[]
 for x,y in pts:
  d=lcm(x.denominator,y.denominator);rec.extend([int(x*d),int(y*d),d])
 return ' '.join(map(str,[name,0,0,a,0,b,len(pts),*rec]))
raw=open('selected-twists.log').readlines();seeds=[]
for s in raw:
 if ' min ' not in s:continue
 m=re.match(r'(\d+) min \[0, 0, 1, 0, (-?\d+)\] change \[(\d+), 0, 0, (\d+)\].+ roots (.+)',s);K,b,u,t,pp=m.groups();g=list(map(Q,re.findall(r'-?\d+(?:/\d+)?',pp)));u=int(u);t=int(t);seeds.append(line(K,1,b,[(g[j]/u**2,(g[j+1]-t)/u**3)for j in range(0,len(g),2)]))
open('saturate-Fermat.in','w').write('\n'.join(seeds)+'\n')
seeds=[]
for s in open('dual-independent-basis.txt'):
 a=s.split();z,a3,b,k,r,rank=a[:6];P=list(map(Q,a[6:]));seeds.append(line(z,a3,b,list(zip(P[::2],P[1::2]))))
open('saturate-dual.in','w').write('\n'.join(seeds)+'\n')
