"""Join guillotine, windmill and Bouwkamp dissections in the same inventory model.

Each feasible MILP count vector is expanded into individual original oblongs and
checked by exact integer area and geometry before a result is reported.
"""
import sys
from balance import build_pool, check_box, solve
from bouwkamp import CODES, DIGEST, decode
from complements import load_catalog
from lift import families
from pinwheels import guillotine, pinwheels

import json
cap=78
pool=build_pool(sys.argv[1],cap,load_catalog())
print('seed-pool',len(pool),flush=True)
layers,recover,clipped=guillotine(cap,20,225,80000)
pins,pinrec=pinwheels(layers,recover,225,5,26)
def add(parent,s,g):
 labels=tuple(sorted(b[0] for b in g))
 if labels[-1]>cap or (parent and labels[-1]>=parent):return
 k=(parent,s,labels)
 if k not in pool:
  check_box(s,s+bool(parent),g)
  pool[k]=g
for l in layers[2:]:
 for w,h,mask in l:
  if w==h or (h==w+1 and w<=cap):
   add(w if w!=h else 0,w,recover(w,h,mask))
for mask,v in pins.items():
 s,g=pinrec(v)
 add(0,s,g)
print('after-guillotine-and-pinwheel',len(pool),flush=True)
# Direct networks from the published, digest-pinned Bouwkamp file.
from urllib.request import urlopen
from hashlib import sha256
data=urlopen(CODES).read();assert sha256(data).hexdigest()==DIGEST
for order_bound in [11,12,13,14,15]:
 networks=0
 for line in data.decode().splitlines():
  r=int(line.split(',')[0].split()[1])
  if r!=order_bound and not (order_bound==11 and r<11):continue
  order,w,h,boxes=decode(line)
  if 100*abs(w-h)>13*min(w,h):continue
  networks+=1
  for mode in (0,1):
   for s,labs,g in families(w,boxes,cap,None,mode,False):
    if mode and s>cap:continue
    add(s if mode else 0,s,g)
 print('network-checkpoint',order_bound,networks,len(pool),flush=True)
 for low,high in [(39,49),(50,60),(61,69),(70,78)]:
  r=solve(pool,low,high,cap,15 if order_bound<15 else 90)
  print(json.dumps(r),flush=True)
  if 'witness' in r:break
 else:continue
 break
