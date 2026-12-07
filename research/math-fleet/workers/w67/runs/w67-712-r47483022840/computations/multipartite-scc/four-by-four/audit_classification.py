"""Independently enumerate all labelled 4-by-4 orientations by adjacency closure."""
from itertools import combinations,permutations
from pathlib import Path
import json
p=Path(__file__).resolve().parent;types=json.loads((p/'types.json').read_bytes());canonical={x['code']:x for x in types['types']}
perm=list(permutations(range(4)))
def canon(cols):
 rowmasks=[sum((not (c>>i&1))<<j for j,c in enumerate(cols))for i in range(4)]
 candidates=[]
 for source in [cols,rowmasks]:
  for per in perm:
   vals=[sum((c>>per[i]&1)<<i for i in range(4))for c in source]
   candidates.append(sum(1<<x for x in vals))
 return min(candidates)
counts={};strong=0;reduced=0;columns_seen=set()
for code in range(65536):
 cols=[sum((code>>(4*i+j)&1)<<i for i in range(4))for j in range(4)]
 rows=[sum((code>>(4*i+j)&1)<<(4+j)for j in range(4))for i in range(4)]+[15^c for c in cols]
 connected=True
 for root in range(8):
  reached=1<<root
  while True:
   new=reached
   for i in range(8):
    if reached>>i&1:new|=rows[i]
   if new==reached:break
   reached=new
  if reached!=255:connected=False;break
 if not connected:continue
 strong+=1
 if len(set(cols))!=4 or len(set(rows[:4]))!=4:continue
 reduced+=1;key=tuple(sorted(cols))
 if key in columns_seen:continue
 columns_seen.add(key);ca=canon(cols);assert ca in canonical;counts[ca]=counts.get(ca,0)+1
assert reduced==15288 and len(columns_seen)==637 and len(counts)==20
tri=list(combinations(range(8),3))
for code,t in canonical.items():
 cols=t['columns'];left=t['left'];right=t['right']
 assert len(set(cols))==len(set(left))==4 and all(right[j]==15^cols[j]for j in range(4))
 rebuilt=[]
 for square in combinations(range(8),4):
  l=[i for i in square if i<4];r=[i-4 for i in square if i>=4]
  if len(l)!=2:continue
  if all(sum(left[i]>>j&1 for j in r)==1 for i in l)and all(sum(right[j]>>i&1 for i in l)==1 for j in r):
   rebuilt.append([tri.index(x)for x in combinations(square,3)])
 assert sorted(rebuilt)==sorted(t['squares'])
assert sum(counts.values())==637
print(json.dumps(dict(all_labelled_orientations=65536,strong_labelled=strong,reduced_labelled=reduced,strong_distinct_column_sets=637,reduced_classes=20,column_set_orbit_counts=counts),sort_keys=True))
