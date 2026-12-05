"""Minimize the translated seed-orbit list for the particular 28-point obstruction."""
from itertools import permutations
from pathlib import Path
import json
root=Path(__file__).parent
f=json.loads((root/'bose-fragment.json').read_text())
w=json.loads((root/'bose-forced-hull.json').read_text())
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def neg(a):return tuple(-x%3 for x in a)
def sub(a,b):return add(a,neg(b))
def enc(a):return sum(x*3**j for j,x in enumerate(reversed(a)))
def dec(n):return tuple((n//(3**j))%3 for j in reversed(range(7)))
seeds=[list(map(tuple,B)) for B in f['long_orbit_seeds']]+[[dec(0),dec(1),dec(2)]]
rules={}
for i,B in enumerate(seeds):
 for a,b,c in permutations(B):
  k=sub(b,a);v=(i,sub(c,a))
  assert k not in rules or rules[k]==v
  rules[k]=v
def witness(ids):
 seen={dec(k)for k in w['seed']};q=[dec(k) for k in w['seed']];trace=[]
 for n,x in enumerate(q):
  for y in q[:n]:
   rule=rules.get(sub(y,x))
   if not rule or rule[0] not in ids:continue
   z=add(x,rule[1])
   if z in seen:continue
   trace.append([enc(x),enc(y),enc(z),rule[0]])
   seen.add(z);q.append(z)
   if len(q)==28:return trace
 return []
ids={rules[sub(dec(y),dec(x))][0] for x,y,z in w['steps']}
for i in sorted(ids):
 if witness(ids-{i}):ids.remove(i)
trace=witness(ids)
assert len(trace)==25 and all(not witness(ids-{i}) for i in ids)
print(json.dumps({'seed':w['seed'],'original_orbit_indices':sorted(ids),'seed_triples':[seeds[i]for i in sorted(ids)],'steps_with_orbit':trace,'fixed_seed_irredundant':True},separators=(',',':')))
