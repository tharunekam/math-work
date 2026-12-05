from itertools import combinations
from pathlib import Path
import json,random,sys
bs=[tuple(map(int,l.split())) for l in Path('root-directions.txt').read_text().splitlines()]
used={tuple(sorted(p)) for b in bs for p in combinations(b,2)}
adj={i:{j for j in range(i+1,67) if (i,j) not in used} for i in range(1,67)}
opts=[]
def ext(r,left):
 if len(r)==6:opts.append(tuple(r));return
 for a in sorted(left):
  if len(left)<6-len(r):break
  left.remove(a);ext(r+[a],left&adj[a])
ext([],set(range(1,67)));print('new physical six-blocks',len(opts),flush=True)
ft=[sum(1<<(b*(b-1)//2+a) for a,b in combinations(row,2)) for row in opts]
conf=[sum(1<<j for j,t in enumerate(ft) if s&t) for s in ft];N=len(ft);best=[];rng=random.Random(247);a=list(range(N))
for _ in range(350):
 rng.shuffle(a);active=(1<<N)-1;cur=[]
 for i in a:
  if active>>i&1:cur.append(i);active&=~conf[i]
 if len(cur)>len(best):best=cur.copy()
# Clique-coloring upper bound on the disjoint-row compatibility graph.
compatible=[((1<<N)-1)^c for c in conf]
visits=0
def solve(keep,active):
 global best,visits
 visits+=1
 if len(keep)>len(best):
  best=keep.copy();print('best additions',len(best),'calls',visits,flush=True)
 if active.bit_count()+len(keep)<=len(best):return
 colors=[];order=[];rem=active;c=0
 while rem:
  c+=1;poss=rem
  while poss:
   bit=poss&-poss;i=bit.bit_length()-1;rem^=bit;poss^=bit;poss&=~compatible[i];colors.append(c);order.append(i)
 for j in range(len(order)-1,-1,-1):
  if len(keep)+colors[j]<=len(best):return
  i=order[j];solve(keep+[i],active&compatible[i]);active^=1<<i
solve([], (1<<N)-1)
add=[opts[i] for i in best];Path('extended-directions.txt').write_text(''.join(' '.join(map(str,r))+'\n' for r in bs+add));Path('extension.json').write_text(json.dumps({'initial_rooted_rows':len(bs),'total_new_candidates':N,'maximum_additions':len(best),'exact_search_nodes':visits,'added':add},indent=2)+'\n');print('exact',len(best),'result',len(bs)+len(best),'states',visits,flush=True)
