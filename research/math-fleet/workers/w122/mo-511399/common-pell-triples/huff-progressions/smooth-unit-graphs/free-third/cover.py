import sys,json,itertools,math,heapq
from collections import defaultdict
from pathlib import Path
from functools import lru_cache
from sympy import factorint
@lru_cache(None)
def sf(n):return math.prod(int(p) for p,e in factorint(n).items() if e%2)
def choose(n):
 arr=json.load(open(f'unit-six-residual-{n}.json'))['survivors']
 inv=defaultdict(set);by=[]
 for i,(a,b,H,D,g) in enumerate(arr):
  r=[]
  for js in itertools.combinations(range(6),3):
   tr=tuple((H[j]//g,D[j]) for j in js);cl=[sf(h*d) for h,d in tr]
   if len(set(cl))<3:continue
   inv[tr].add(i);r.append(tr)
  assert r;by.append(r)
 counts={k:len(v) for k,v in inv.items()};queue=[(-v,max(h for h,d in k),k) for k,v in counts.items()];heapq.heapify(queue)
 remaining=set(range(len(arr)));coverage=[]
 while remaining:
  neg,_,t=heapq.heappop(queue);v=len(inv[t]&remaining)
  if v!=-neg:heapq.heappush(queue,(-v,max(h for h,d in t),t));continue
  covered=sorted(inv[t]&remaining);assert covered
  coverage.append((t,covered));remaining.difference_update(covered)
 P=Path(f'unit-triple-cover-{n}.json');P.write_text(json.dumps(coverage,separators=(',',':')))
 print(n,len(arr),len(coverage),P.stat().st_size,max(max(h for h,d in t) for t,c in coverage),flush=True)
if __name__=='__main__':choose(int(sys.argv[1]))
