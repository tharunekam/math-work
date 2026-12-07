import collections,gzip,itertools,json,sys
from pathlib import Path
base=Path(__file__).resolve().parent
inputs=Path(sys.argv[1])
allrows=gzip.open(inputs/'485-all-rows.gz','rt')
words=(inputs/'485.words').read_text().splitlines()
kept={int(x.split()[0]) for x in (base/'complete.log').read_text().splitlines()}
tally=collections.Counter()
types=collections.Counter()
for n,l in enumerate(allrows):
 if n not in kept:continue
 model,*r=map(int,l.split());out=[{j for j in range(18) if s>>j&1} for s in r];inc=[{j for j in range(18) if i in out[j]} for i in range(18)];bl=[frozenset(range(18))-a-b for a,b in zip(out,inc)]
 groups=set(bl)
 triples=set();missing=[];cycles=[]
 for t,w in zip(itertools.combinations(range(18),3),words[model]):
  s=set(t);fd=all(len(out[i]&s)<2 and bl[i]&s!=s for i in t)
  if w=='1':
   triples.add(frozenset(t));assert fd
  if fd and w=='0':missing.append(t)
 for t in itertools.combinations(range(18),4):
  s=set(t)
  if all(len(out[i]&s)==len(inc[i]&s)==1 for i in t):cycles.append(t)
 assert cycles and all(any(set(t)<=set(c) for t in missing) for c in cycles)
 def prune(V):
  for i,j in itertools.combinations(sorted(V),2):
   if j in bl[i] and all(frozenset((i,j,k)) not in triples or k in out[i]&out[j] for k in V-{i,j}):
    a=prune(V-{i});b=prune(V-{j});return a|b
  return {len(V)}
 terminal=prune(frozenset(range(18)))
 key=(tuple(sorted(map(len,groups))),len(missing),len(cycles),tuple(sorted(terminal)))
 tally[key]+=1
 if n==min(kept):print('example',model,r,groups,missing,cycles,flush=True)
print(tally)
