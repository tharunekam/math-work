from shape import solve
import json
base=[1,2,4,5,10,11,13,14,28,29,31,35,40]
lo,hi=180,200;records=[]
def assess(n,q):
 for cap in [5000,25000]:
  a=solve(n,q,cap)
  if a['exit'] in [10,20]:
   records.append(a);return a
 raise ValueError(('indeterminate',n,q))
while hi-lo>1:
 n=(lo+hi)//2;r=assess(n,base)
 if r['exit']==20:hi=n
 else:lo=n
print('threshold',lo,hi,flush=True)
records.extend([assess(lo,base),assess(hi,base)])
sets=[]
for order in [base,base[::-1],base[::2]+base[1::2]]:
 keep=base.copy()
 for x in order:
  trial=[y for y in keep if y!=x];result=assess(hi,trial)
  if result['exit']==20:keep=trial
 print('minimal',keep,flush=True)
 for x in keep:
  assert assess(hi,[y for y in keep if y!=x])['exit']==10
 assert assess(hi,keep)['exit']==20
 if keep not in sets:sets.append(keep)
from pathlib import Path
p=Path('/home/agent/w117-ext3-2188/shapes/frontier.json')
p.write_text(json.dumps({'lo':lo,'hi':hi,'full_seed':base,'minimal_shapes':sets,'records':records},separators=(',',':'))+'\n')
