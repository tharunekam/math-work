"""Check grouping aligned lane indices within each existing outer proof.

These disjoint multicase measurements use immutable rows, the same reserves and
the same price tests. A positive numerical result still requires a proof
connecting each route's recorded board to the existing board soundness theorem.
"""
from pathlib import Path
from collections import Counter
import json,sys
b=Path(__file__).resolve().parent
exec((b/'merge_boards.py').read_text().partition('\ns={}\n')[0])
book=Counter()
out={}
for cap in [int(arg) for arg in sys.argv[1:]] or [240]:
 counts=Counter(); hist=Counter()
 for ix,k in keys.items():
  clusters=[[],[]]
  def visit(i):
   o=data[i][3];du=int(len(set(o))!=len(o));clusters[du].append(i)
   for c in kid[i]:
    if key(c) not in cut[ix]:visit(c)
  visit(where[k])
  def accept(xs):
   if not xs:return
   ok,n=board(xs)
   if not ok:
    if len(xs)==1:raise ValueError(f'uncertifiable singleton {xs}')
    counts['failed_combinations']+=1
    mid=len(xs)//2;accept(xs[:mid]);accept(xs[mid:]);return
   counts['boards']+=1;counts['row_tests']+=n;counts['states']+=len(xs);hist[len(xs)]+=1
  for xs in clusters:
   for start in range(0,len(xs),cap):accept(xs[start:start+cap])
  if ix%25==0:print(ix,cap,dict(counts),flush=True)
 out[cap]={'counts':dict(counts),'sizes':dict(hist)}
 print(cap,counts,flush=True)
 (b/'batched-board-scan.json').write_text(json.dumps(out,indent=2)+'\n')
