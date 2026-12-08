from pathlib import Path
from functools import lru_cache
from collections import Counter
import itertools,json
allm=[list(map(int,z.split(','))) for z in open('cyclic-all.csv')]
def find(row):
 adj=[0]*12
 for r in row:
  for i in range(12):
   if r>>i&1:adj[i]|=r^(1<<i)
 @lru_cache(None)
 def search(rem):
  if not rem:return ()
  i=min((i for i in range(12) if rem>>i&1),key=lambda i:(adj[i]&rem).bit_count())
  choices=rem&adj[i]
  while choices:
   bit=choices&-choices;choices-=bit;j=bit.bit_length()-1
   got=search(rem^(1<<i)^bit)
   if got is not None:return ((i,j),)+got
  return None
 return search(4095)
out=[find(r) for r in allm]
print(Counter((len(r),ok is not None) for r,ok in zip(allm,out)))
Path('shadow-matches.json').write_text(json.dumps(out))
