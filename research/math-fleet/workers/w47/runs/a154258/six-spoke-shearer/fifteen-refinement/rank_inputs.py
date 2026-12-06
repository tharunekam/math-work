from itertools import combinations,product
from math import prod
from fractions import Fraction
import hashlib,json
from pathlib import Path
V=(7,11,13,17,19,23,29,31)
raw={int(k):v for k,v in json.loads(Path(__file__).with_name('rank_inputs.json').read_text()).items()}
assert hashlib.sha256(json.dumps(raw,separators=(',',':'),sort_keys=True).encode()).hexdigest()=='1fad4aa5f33a36753b39bccf88fd887e4d5bc19d9f2f7cfa702a02da49698e1e'
R={}
for k,s in raw.items():
 a=list(map(int,s.split(','))); sets=list(combinations(V,k));assert len(a)==2*len(sets)
 for i,u in enumerate(sets):R[frozenset(u)]=tuple(a[2*i:2*i+2])
def cap(h,B):
 k=1; count=0; cost=0
 while True:
  hi=((1<<(k+1))-2)//h; lo=max(1,((1<<k)-1+h-1)//h); n=max(0,hi-lo+1)
  if cost+k*n>B:return count+(B-cost)//k
  cost+=k*n;count+=n;k+=1
for u in combinations(V,6):
 d=prod(u);phi=prod(q-1 for q in u);R[frozenset(u)]=(cap(2*d,(7*phi+640)//10),cap(6*d,(14*phi+1280)//10))

