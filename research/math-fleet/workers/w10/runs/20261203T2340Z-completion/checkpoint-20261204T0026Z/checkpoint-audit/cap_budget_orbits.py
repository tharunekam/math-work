"""D4 classification of the exact 14-hole distribution over the nine physical regions on the 33-square."""
from itertools import product
from collections import Counter,defaultdict
from pathlib import Path
import json
def transf(a,op):
 r=[list(a[i:i+3]) for i in (0,3,6)]
 if op>=4:r=[row[::-1] for row in r]
 for _ in range(op%4):r=list(map(list,zip(*r[::-1])))
 return tuple(k for row in r for k in row)
def caps(a):
 return (sum(a[:3]),sum(a[6:]),sum(a[::3]),sum(a[2::3]))
def enum():
 seen=defaultdict(set)
 for corners in product(range(2,9),repeat=4):
  A,B,C,D=corners;spare=14-sum(corners)
  if spare<0:continue
  for e in range(2):
   for u,v,w in product(range(spare+1),repeat=3):
    x=spare-u-v-w-e
    if x<0:continue
    arr=(A,u,B,v,e,w,C,x,D);m=min(caps(arr))
    if m<5:continue
    orbit=[transf(arr,i) for i in range(8)]
    rep=min(a for a in orbit if caps(a)[0]==m)
    seen[m].add(rep)
 out={}
 for m,rr in sorted(seen.items()):
  rr=sorted(rr)
  summary=Counter(tuple(sorted((r[0],r[2],r[6],r[8]))) for r in rr)
  print(m,len(rr),'two-hole',sum(2 in (r[0],r[2],r[6],r[8]) for r in rr),'without',sum(2 not in (r[0],r[2],r[6],r[8]) for r in rr),summary)
  out[m]=rr
 Path('physical-nine-region-budgets.json').write_text(json.dumps(out,separators=(',',':')))
if __name__=='__main__':enum()
