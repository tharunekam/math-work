"""Check every recorded isomorphism without sharing the native code's search or
representation. The two native enumerators separately establish coverage of
the admissible links; this replay only establishes validity of listed maps.
Run inside a census directory containing sN, sNeK, map_sNeK.
"""
import hashlib,json,sys
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from collections import Counter
def read(path):
 return Path(path).read_text().splitlines()
@lru_cache(maxsize=256)
def decode(n,mask):
 dictionary=list(combinations(range(n),3))
 assert len(mask)==len(dictionary) and set(mask)<=set('01')
 return frozenset(t for bit,t in zip(mask,dictionary) if bit=='1')
def stage(n):
 parents=read(f's{n-1}')
 d=list(combinations(range(n-1),2));local={}
 for fname in sorted(Path('.').glob(f'map_s{n}e*')):
  k=int(str(fname).split('e')[-1]); children=read(f's{n}e{k}');seen=set()
  for trace in read(fname):
   sid,link,tid,encoded=trace.split()
   assert (sid,link) not in seen
   seen.add((sid,link));p=tuple(int(c,16) for c in encoded)
   assert sorted(p)==list(range(n)) and len(link)==len(d) and set(link)<=set('01')
   old=decode(n-1,parents[int(sid)])
   added=[(i,j,n-1) for bit,(i,j) in zip(link,d) if bit=='1']
   source=old.union(added)
   target=decode(n,children[int(tid)])
   assert len(source)==k==len(target)
   assert {tuple(sorted(p[i] for i in t)) for t in source}==target
  local[k]={'maps':len(seen),'sha256':hashlib.sha256(fname.read_bytes()).hexdigest()}
 return local
if __name__=='__main__':
 report={n:stage(n) for n in map(int,sys.argv[1:])}
 print(json.dumps(report,sort_keys=True))
