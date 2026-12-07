"""Verify supplied GL(6,3) maps on physical rays and every constraint passed to the matcher."""
import json
from itertools import product
from pathlib import Path
import numpy as np
v=np.array(list(product(range(3),repeat=6)),dtype=int)[:,::-1]
powers=3**np.arange(6);index=np.arange(729);rep=np.minimum(index,(2*v%3)@powers)
def parse(s):
 r=list(map(int,s.split()));i=r.pop(0);p=r[:19];B=[r[j:j+4] for j in range(19,43,4)]
 k=r[43];sat=r[44:44+k];e=r[44+k];E=[r[j:j+2] for j in range(45+k,len(r),2)];assert len(E)==e
 return i,(p,B,sat,E)
rows=dict(parse(r) for r in Path('nine-matching-input.txt').read_text().splitlines())
def normalized(A,xy):
 return {tuple(sorted(A[i] for i in t)) for t in xy}
def apply(a,b,M):
 u,B,S,E=rows[a];v0,D,T,F=rows[b];Y=rep[(v@M%3)@powers]
 assert len(set(Y))==365
 X=Y[u];assert set(X)==set(v0) and set(X[:4])==set(v0[:4])
 assert normalized(X,B)==normalized(v0,D) and normalized(X,E)==normalized(v0,F)
 assert set(X[S])=={v0[j] for j in T}
 seen=set();out=[]
 for h in range(4):
  covered={x for t in B if h in t for x in t}
  out.extend((h,x) for x in range(4,19) if x not in covered)
 for h in range(4):
  covered={x for t in D if h in t for x in t}
  seen.update(tuple(sorted((v0[h],v0[x]))) for x in range(4,19) if x not in covered)
 assert normalized(X,out)==seen
def partition(groups,key,nk,lk):
 seen=set();reps=set()
 for g in groups:
  target=g['representative'];assert target not in reps;reps.add(target)
  for e in g[key]:
   i=e[nk];assert i not in seen;seen.add(i);apply(i,target,np.array(e[lk]))
 return seen,reps
allroots,first=partition(json.load(open('nine-matching-orbits.json')),'images','id','basis')
first0,last=partition(json.load(open('nine-intrinsic-orbits.json')),'prior','representative','change_of_coordinates')
assert set(rows)==allroots and first==first0 and len(last)==42
p=Path('nine-final-input.txt');p.write_text(''.join(s+'\n' for s in Path('nine-matching-input.txt').read_text().splitlines() if int(s.split()[0]) in last))
print('Verified both GL(6,3) partitions and actual matching inputs:',len(allroots),len(first),len(last))
