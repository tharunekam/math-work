import argparse,base64,hashlib,itertools,json,zlib
from collections import defaultdict
def add(a,b):
 t=0
 for j in range(7):
  t+=((a%3+b%3)%3)*3**j
  a//=3
  b//=3
 return t
neg=[add(i,i) for i in range(2187)]
def rep(i):return min(i,neg[i])
def decode(k):return divmod(k,2187)
from functools import lru_cache
@lru_cache(maxsize=None)
def line(d,t):
 sides={d,rep(add(d,t)),rep(add(d,neg[t]))}
 return min(sides)*2187+t, sides|{rep(t)}
def verify(dataset,receipt):
 b=open(dataset,'rb').read()
 assert hashlib.sha256(b).hexdigest()==receipt['exported_input_sha256']
 rows=iter(b.splitlines()); num=int(next(rows));assert num==109
 native=set()
 original=set()
 for _ in range(num):
  d,t=map(int,next(rows).split());k,s=line(d,t);original.add(k)
  if t:native.update(s)
 assert len(native)==144
 n=int(next(rows));assert n==59987
 postings=defaultdict(list);owners=[]
 for idx in range(n):
  h,i,*cells=map(int,next(rows).split());assert len(cells)==26
  supplied=set()
  for d,t in zip(cells[::2],cells[1::2]):
   key,support=line(d,t)
   if key not in original:supplied.add(key)
  owners.append(supplied)
  for k in supplied:
   d,t=decode(k)
   if t and line(d,t)[1]&native:postings[k].append(idx)
 assert next(rows,None) is None and len(postings)==33125
 rebuilt=[]
 for k,ids in sorted(postings.items()):
  common=set.intersection(*(owners[j] for j in ids))
  common.discard(k)
  rebuilt.append([k,len(ids),sorted(common)])
 raw=zlib.decompress(base64.b64decode(receipt['groups_zlib_base64']))
 assert hashlib.sha256(raw).hexdigest()==receipt['groups_raw_sha256']
 assert json.loads(raw)==rebuilt
 return {'optional_native_antecedents':len(postings),'singletons':sum(len(v)==1 for v in postings.values()),'with_new_facts':sum(bool(x[2]) for x in rebuilt),'directed_implications':sum(len(x[2]) for x in rebuilt)}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('exported_rows');p.add_argument('receipt');args=p.parse_args()
 print(json.dumps(verify(args.exported_rows,json.load(open(args.receipt))),sort_keys=True))
