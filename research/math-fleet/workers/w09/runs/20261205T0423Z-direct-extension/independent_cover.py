from pathlib import Path
import sys,json,time
from functools import lru_cache
from fractions import Fraction

def solve(m):
 rows=[]
 for line in Path('independent48.txt').read_text().splitlines():
  a=list(map(int,line.split())); e=list(zip(a[1::2],a[2::2]))
  if all(0<=u<m and 1<=v<=m for u,v in e):
   rows.append(sum((1<<u)+(1<<(m+v-1)) for u,v in e))
 incid=[0]*(2*m)
 for j,mask in enumerate(rows):
  x=mask
  while x:
   l=x&-x; x^=l;incid[l.bit_length()-1]|=1<<j
 conflicts=[]
 for mask in rows:
  x=mask;c=0
  while x:
   l=x&-x;x^=l;c|=incid[l.bit_length()-1]
  conflicts.append(c)
 nodes=0;memo=set();full=(1<<(2*m))-1
 def go(uncovered,avail):
  nonlocal nodes
  nodes+=1
  if not uncovered:return True
  if uncovered in memo:return False
  x=uncovered;best=None;size=len(rows)+1
  while x:
   l=x&-x;x^=l;poss=incid[l.bit_length()-1]&avail; n=poss.bit_count()
   if n<size:
    best=poss;size=n
    if n==0:break
  while best:
   l=best&-best;best^=l;j=l.bit_length()-1
   if go(uncovered^rows[j],avail&~conflicts[j]):return True
  memo.add(uncovered);return False
 t=time.monotonic();ok=go(full,(1<<len(rows))-1)
 return dict(M=m,rows=len(rows),nodes=nodes,memo=len(memo),exists=ok,seconds=round(time.monotonic()-t,3))
for m in map(int,sys.argv[1:]):
 print(json.dumps(solve(m)),flush=True)
