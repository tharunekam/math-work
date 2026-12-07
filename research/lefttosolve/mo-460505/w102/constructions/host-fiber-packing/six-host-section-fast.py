# Exact short-set completion on surviving largest mixed groups.
# Use the published graph normal form, independently of previous clique output.
from itertools import product,combinations
from collections import Counter
F=range(3);R=list(product(F,repeat=2));M=list(product(R,repeat=2));Q=[(1,0),(0,1),(1,1),(1,2)]
D=[(1,0,0),(0,1,0),(0,0,1),(1,1,1)];E=[((0,1,0),(0,0,1)),((1,0,0),(0,0,1)),((1,0,0),(0,1,0)),((1,0,0),(0,1,0))]
P5=[x for x in product(F,repeat=5) if any(x) and next(y for y in x if y)==1];ix={x:i for i,x in enumerate(P5)}
norm=lambda x:tuple((next(y for y in x if y)*y)%3 for y in x)
conf=[[0]*len(P5) for _ in P5]
for i,j in combinations(range(len(P5)),2):
 a,b=P5[i],P5[j];c=ix[norm(tuple((x+y)%3 for x,y in zip(a,b)))];d=ix[norm(tuple((x-y)%3 for x,y in zip(a,b)))];conf[i][j]=conf[j][i]=(1<<c)|(1<<d)
def pts(mask):
 while mask:
  b=mask&-mask;mask^=b;yield b.bit_length()-1
H=[ix[x+(0,0)] for x in D];base=sum(1<<i for i in H);start=0
for i,j in combinations(H,2):start|=conf[i][j]
def extend(mask,forbid,new):
 for p in pts(new&~mask):
  if forbid>>p&1:return None
  for j in pts(mask):forbid|=conf[p][j]
  mask|=1<<p
 return mask,forbid
def host(m,g):
 mask=0
 for q in Q:
  u=sum(x*y for x,y in zip(m[0],q))%3;v=sum(x*y for x,y in zip(m[1],q))%3
  for s in F:
   h=tuple((s*D[g][i]+u*E[g][0][i]+v*E[g][1][i])%3 for i in F)
   mask|=1<<ix[norm(h+q)]
 assert mask.bit_count()==12
 return mask
L=[[host(m,g) for m in M] for g in range(4)]
a0=host(((0,0),(0,0)),0);a1=host(((1,0),(0,1)),0)
A2=[a for a in L[0] if not a&(a0|a1)];assert len(A2)==27
# Enumerate every exact short cap of size <=15 around the six hosts.
import networkx as nx
from math import comb
Hfull=sum(1<<i for i,x in enumerate(P5) if x[3:]==(0,0))
allmask=(1<<len(P5))-1
stats=Counter();profile=Counter();matches=Counter()
A=(a0,a1);B=[]
for g in range(1,4):
 C=[]
 for b in L[g]:
  i,j=b&a0,b&a1
  if i.bit_count()!=1 or j.bit_count()!=1:continue
  if extend(base,start,i|j) is not None:C.append((b,i|j))
 B.append(C)
for (b,s),(c,t),(d,u) in product(*B):
 i,j,l=b&c,b&d,c&d
 if any(x.bit_count()!=1 for x in (i,j,l)):continue
 union=s|t|u|i|j|l;hosts=A+(b,c,d)
 if any((h&union).bit_count()>3 for h in hosts):continue
 ext=extend(base,start,union)
 if ext is None:continue
 stats['forced branches']+=1
 occupied=Hfull
 for h in hosts:occupied|=h
 seen=set();complete=set()
 def check(mask):
  n=mask.bit_count();stats['cap sections']+=1;profile[n]+=1
  free=allmask&~(occupied|mask)
  vertices=edges=0
  for a,b in combinations(pts(mask),2):
   pair=conf[a][b]
   if pair&free==pair:
    vertices|=pair;edges+=1
  maximum=min(edges,vertices.bit_count()//2)
  matches[n,maximum]+=1
 def extra(mask,forbid,available):
  check(mask)
  if mask.bit_count()==15:return
  for p in pts(available&~forbid):
   e=extend(mask,forbid,1<<p)
   assert e is not None
   extra(*e,available&~((1<<(p+1))-1))
 def fill(mask,forbid):
  if mask in seen:return
  seen.add(mask)
  if mask.bit_count()>15:return
  counts=[(mask&h).bit_count() for h in hosts]
  if max(counts)>3:return
  if min(counts)==3:
   complete.add(mask);extra(mask,forbid,allmask&~occupied);return
  blocked=forbid|mask
  for i,h in enumerate(hosts):
   if counts[i]==3:blocked|=h
  options=[(h&~blocked).bit_count() if counts[i]<3 else 99 for i,h in enumerate(hosts)]
  i=min(range(len(hosts)),key=lambda j:options[j]-(3-counts[j]))
  if options[i]<3-counts[i]:return
  for p in pts(hosts[i]&~blocked):
   e=extend(mask,forbid,1<<p)
   if e is not None:fill(*e)
 fill(*ext)
 stats['completed host caps']+=len(complete)
 stats['fill nodes']+=len(seen)
print(dict(stats));print('profiles',sorted(profile.items()));print('match maxima',[(n,max(m for (k,m) in matches if k==n)) for n in sorted(profile)]);print('match hist', sorted(matches.items()))
