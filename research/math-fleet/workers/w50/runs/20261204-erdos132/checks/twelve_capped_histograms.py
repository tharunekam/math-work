from itertools import combinations_with_replacement,permutations,product
from functools import lru_cache
from collections import Counter
import json
from pathlib import Path
data=json.loads((Path(__file__).resolve().parents[1]/'finite/ten-site-five-distance-words.json').read_text())['models']
sorted_h={tuple(sorted(s['word'].count(str(i)) for i in range(5))) for s in data}
perm=sorted({w for t in sorted_h if max(t)<=13 for w in permutations(t)})
def possible(H,heavy=11,unbalanced=False):
 choices=[q for p in perm if all(h>=k for h,k in zip(H,p)) for q in [tuple(h-k for h,k in zip(H,p))]]
 rows=sorted(choices)
 target=tuple(2*h for h in H)
 if not rows:return [],None
 @lru_cache(None)
 def go(k,t,remaining,changed):
  if k==0:return () if not any(t) and (changed or not unbalanced) else None
  if any(x<k*min(q[i] for q in rows) or x>k*max(q[i] for q in rows) for i,x in enumerate(t)):return None
  for q in rows:
   if int(max(q)>=6)<=remaining and all(x>=y for x,y in zip(t,q)):
    tail=go(k-1,tuple(x-y for x,y in zip(t,q)),remaining-int(max(q)>=6),changed or q!=(2,2,2,2,2))
    if tail is not None:return (q,)+tail
  return None
 return rows,go(11,target,heavy,False)
summary={'unrestricted':[], 'at_most_three_large_unbalanced':[]}
for H in combinations_with_replacement(range(3,14),5):
 if sum(H)!=55:continue
 for key,mc,ub in [('unrestricted',11,False),('at_most_three_large_unbalanced',3,True)]:
  opts,sol=possible(H,mc,ub)
  if sol:summary[key].append(dict(histogram=H,rows=sol))
assert [x['histogram'] for x in summary['unrestricted']]==[(9,10,10,13,13),(11,11,11,11,11)]
assert not summary['at_most_three_large_unbalanced']
print(json.dumps(summary,indent=2))
