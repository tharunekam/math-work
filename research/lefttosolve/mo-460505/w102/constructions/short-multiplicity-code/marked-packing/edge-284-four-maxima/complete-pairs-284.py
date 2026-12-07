"""Search necessary physical 48 two-mark plane matchings on each of the two K sections."""
import sys,json,itertools
from pathlib import Path
from collections import Counter
from itertools import combinations
N=729
def ar(a,b):
 k=1;q=0
 while a or b:q+=k*((a%3+b%3)%3);a//=3;b//=3;k*=3
 return q
A=[[ar(i,j) for j in range(N)] for i in range(N)];O=[A[i][i] for i in range(N)]
def rep(a):return min(a,O[a])
def span(a,b):
 return {0,a,b,O[a],O[b],A[a][b],A[O[a]][b],A[a][O[b]],A[O[a]][O[b]]}
data=run=__import__('runpy').run_path('low-pairs-284.py')
labels=data['singles']+data['required'];saturated=[0,1,2,3,13,14,15,17,18];perfect=(0,1,2,3,17,18)
class Engine:
 def __init__(self,V):
  self.V=V;self.E=[];self.group=[0]*48;self.inc=[[0]*N for k in range(19)];self.pos=[0]*N;self.occ=[0]*N;self.bad=[0]*N
  self.section={};cant=set(V)
  for i,B in enumerate(data['coreblocks']):
   for a,b in combinations(B,2):
    for q in data['sec'](V[a],V[b]):
     cant.add(q)
     if a in saturated and b in saturated:self.section[q]=-1
  for ix,(a,b) in enumerate(labels):
   for q in data['sec'](V[a],V[b]):
    assert q not in cant;cant.add(q)
    if a in saturated and b in saturated:self.section[q]=ix
  # Every positive exterior mark participates in a pivot plane. Its radial ray may not already be occupied by an original nonshort section.
  for ix,(a,b) in enumerate(labels):
   U=span(V[a],V[b]);seen=set(U)
   for r in range(1,N):
    if r in seen:continue
    C=sorted(A[r][u] for u in U);seen.update(C)
    if any(rep(w) in V for w in C):continue
    for x,y in combinations([x for x in C if rep(x) not in cant],2):
     difference=rep(A[x][O[y]])
     if difference in (V[a],V[b]):continue
     n=len(self.E);bit=1<<n;neg=[w for w in C if w!=x and w!=y];self.E.append((ix,a,b,x,y,neg));self.group[ix]|=bit
     for z in (x,y):
      self.pos[z]|=bit;self.inc[a][z]|=bit;self.inc[b][z]|=bit
     for z in C:self.occ[z]|=bit
     for z in neg:self.bad[z]|=bit
  self.forbidNode=[0]*N;self.banEdge=[];self.all=(1<<len(self.E))-1
  allowedH=[0]*19
  for ix,(a,b) in enumerate(labels):allowedH[a]|=self.group[ix];allowedH[b]|=self.group[ix]
  for z in range(1,N):
   if not self.pos[z]:continue
   ban=self.occ[O[z]]|self.bad[z]
   for u in V:
    for g in (u,O[u]):ban|=self.pos[A[z][g]]
   for q,cls in self.section.items():
    if cls==-1:
     ban|=self.pos[A[z][q]]|self.pos[A[z][O[q]]]
   for j in saturated:
    for y in (A[z][V[j]],A[z][O[V[j]]]):
     ban|=self.occ[y]&~allowedH[j];ban|=self.pos[O[y]]
   self.forbidNode[z]=ban
  for ix,a,b,x,y,neg in self.E:
   ban=self.group[ix]|self.inc[a][x]|self.inc[a][y]|self.inc[b][x]|self.inc[b][y]
   for n in neg:ban|=self.occ[n]|self.pos[O[n]]
   self.banEdge.append(ban)
  self.first=min(range(48),key=lambda k:self.group[k].bit_count())
  self.lookup={(ix,x,y):i for i,(ix,a,b,x,y,ng) in enumerate(self.E)}
  self.solution=None
 def recurse(self,n,banned=0,assigned=(),V=(),covered=(),filled=0):
  self.steps+=1
  if self.steps>self.limit:raise TimeoutError
  ix,a,b,x,y,ng=self.E[n];bits=(1<<a)|(1<<b);banned|=self.banEdge[n]
  V=list(V);C=list(covered);assigned=(*assigned,n);filled|=1<<ix
  force=set()
  for z in (x,y):
   if z in V:C[V.index(z)]|=bits;continue
   if len(V)==18:self.term['nineteen']+=1;return
   banned|=self.forbidNode[z]
   for w in V:
    banned|=self.pos[O[A[z][w]]]
    direction=rep(A[z][O[w]])
    if direction in self.section:
     j=self.section[direction]
     if j<0:self.term['double-point']+=1;return
     k=self.lookup.get((j,min(z,w),max(z,w)))
     if k is None:self.term['missing-crossing']+=1;return
     if k not in assigned:force.add(k)
   V.append(z);C.append(bits)
  if any(banned>>k&1 for k in force):self.term['forced-crossing']+=1;return
  active=self.all^banned;opts=self.all;m=1<<30
  for z,c in zip(V,C):
   for j in perfect:
    if (c>>j)&1:continue
    D=self.inc[j][z]&active;k=D.bit_count()
    if not k:self.term['matching']+=1;return
    if k<m:m=k;opts=D
  todo=((1<<48)-1)^filled
  while todo:
   i=todo&-todo;todo^=i;j=i.bit_length()-1;D=self.group[j]&active;k=D.bit_count()
   if not k:self.term['unfilled']+=1;return
   if k<m:m=k;opts=D
  if len(assigned)==48:
   assert len(V)==18;self.solution=assigned;return
  if force:opts=1<<min(force)
  while opts and self.solution is None:
   u=opts&-opts;opts^=u;self.recurse(u.bit_length()-1,banned,assigned,tuple(V),tuple(C),filled)
 def roots(self):
  return [i for i,(ix,a,b,x,y,ng) in enumerate(self.E) if ix==self.first and (x,y)<tuple(sorted((O[x],O[y])))]
def main():
 n,L,U,cap=map(int,sys.argv[1:5]);D={d['id']:d['points'] for d in json.loads(Path('last-two-284.json').read_text())};S=Engine(D[n]);R=S.roots()
 print(json.dumps(dict(orbit=n,first=S.first,roots=len(R),options=len(S.E),counts=[b.bit_count() for b in S.group])),flush=True)
 for j in range(L,min(U,len(R))):
  S.steps=0;S.limit=cap;S.term=Counter();S.solution=None
  try:S.recurse(R[j]);status='witness' if S.solution else 'excluded'
  except TimeoutError:status='open'
  data=dict(orbit=n,root=j,edge=S.E[R[j]][:5],nodes=S.steps,terminals=dict(S.term),status=status)
  if S.solution:data['construction']=[S.E[n][:5] for n in S.solution]
  print(json.dumps(data,separators=(',',':')),flush=True)
if __name__=='__main__':main()
