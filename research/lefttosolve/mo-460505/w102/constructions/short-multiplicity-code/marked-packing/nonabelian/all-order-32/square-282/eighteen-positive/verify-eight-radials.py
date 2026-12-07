"""Independently reconstruct every point, host-ordinary ray and forbidden pivot line."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
def digits(n):return tuple((n//3**i)%3 for i in range(6))
def code(t):return sum(3**i*x for i,x in enumerate(t))
V=list(map(digits,range(729)));neg=[code([(-y)%3 for y in v])for v in V];ray=[min(i,neg[i])for i in range(729)]
def third(a,b):return ray[code([(x+y)%3 for x,y in zip(V[a],V[b])])]
def rest(a,b):return (third(a,b),third(a,neg[b]))
def main():
 cells=json.loads(Path('signed-subsystems.json').read_bytes());reported=[list(map(int,s.split()))for s in Path('inside-eight-base.log').read_text().splitlines()]
 rays={v for v in range(1,729)if ray[v]==v};cnt=Counter()
 for i,line in enumerate(Path('rank-six-eight-all.tsv').read_text().splitlines()):
  j,word,d,*X=map(int,line.split());assert d==6
  Q=cells[j]['blocks'];C=set(X);forbidden=C|{y for a,b in combinations(X,2)for y in rest(a,b)}
  O=set()
  for B in Q:
   ordinary={y for e,f in combinations(B,2)for y in rest(X[e],X[f])}
   assert len(ordinary)==9 and not ordinary&O;O.update(ordinary)
  unowned=rays-forbidden;remaining=set(unowned)
  for x in X:
   for o in O:remaining.difference_update(rest(x,o))
  assert reported[i]==[i,j,word,len(unowned),len(remaining),0] and not remaining
  cnt['tested']+=len(rays);cnt['after_cap']+=len(unowned);cnt['after_radial']+=len(remaining)
 print('PASS 40 rank-six images:',dict(cnt))
if __name__=='__main__':main()
