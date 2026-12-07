"""Materialize every signed local table on the strict physical native bank."""
import argparse,base64,hashlib,json,runpy,struct,zlib
from pathlib import Path
from functools import lru_cache
from verify import pilot,op,rep
here=Path(__file__).resolve().parent
def main():
 import sys
 pairdoc=json.loads(Path(sys.argv[1]).read_bytes())
 rootsdoc=json.loads(Path(sys.argv[2]).read_bytes())
 negpairs={tuple(t) for t in pairdoc['normalized_directions']}
 markfile=pilot/'full-unpointed.txt'
 lines=markfile.read_text().splitlines()
 axes=list(map(int,lines[0].split()));I={d:i for i,d in enumerate(axes)}
 anchor={axes[int(i)] for i in lines[1].split()[1:]}
 known={int(a):int(t) for a,t in (x.split() for x in (pilot/'D112-signed.txt').read_text().splitlines())}
 nonshort={a for a,t in known.items() if t} | {int(line.split()[0]) for line in (pilot/'D112-compulsory-host.txt').read_text().splitlines() if line.endswith(' 1')}
 dropped={(h,q) for g,h,q in json.loads((pilot/'unpointed-restamp-908233.json').read_bytes())['dropped_group_rows']}
 src=json.loads((pilot/'D112-signed-bare665610.json').read_bytes());M=zlib.decompress(base64.b64decode(src['bitmask_zlib_base64']))
 assert hashlib.sha256(M).hexdigest()==src['raw_sha256']
 def ok(a,t):
  k=a*2187+t
  return known.get(a,t)==t and not (M[k>>3]&(1<<(k%8)))
 def norm(d,t):return min(d,rep(op(d,t,1)),rep(op(d,t,-1)))*2187+t
 @lru_cache(None)
 def physical(plane):
  from itertools import combinations
  return {frozenset((a,b,rep(op(a,b,1)),rep(op(a,b,-1)))) for a,b in combinations(plane,2)}
 from itertools import combinations,product
 family={norm(d,t) for d,t in known.items() if t}
 native={}
 for i,row in enumerate(lines[3:]):
  h,q,g,*ds=map(int,row.split())
  if (h,q) in dropped:continue
  pp=tuple(axes[d] for d in ds);sh=frozenset(x for j,x in enumerate(pp) if (q>>j)&1);lo=set(pp)-sh
  if sh&nonshort or any(e in negpairs for e in combinations(sorted(sh|anchor),2)):continue
  assert all(ok(d,0) for d in sh)
  pl=physical(pp); trip=[]
  for line in pl:
   for d in line:
    arm=line-{d}
    if arm<=lo:
     a=min(arm)
     vals=tuple(2187*a+t for t in (d,op(0,d,-1)) if all(ok(x,t) for x in arm))
     if vals:trip.append((line,arm,vals))
  options=set()
  for x,y,z in combinations(trip,3):
   if len(x[1]|y[1]|z[1])!=9:continue
   if any(not any(v[0]!=line and v[1]&line for v in (x,y,z)) for line in pl):continue
   options.update(tuple(sorted(o)) for o in product(x[2],y[2],z[2]))
  assert options,(h,q)
  native[i]=(h,q,sorted(options))
  for a in options:family.update(a)
 assert len(native)==10421
 print('templates',sum(len(t[2]) for t in native.values()),'families',len(family),flush=True)
 by={k:set() for k in family}
 raw=zlib.decompress(base64.b64decode(rootsdoc['uleb_zlib_base64']))
 assert hashlib.sha256(raw).hexdigest()==rootsdoc['uleb_sha256']
 def ints():
  v=n=0
  for b in raw:
   v|=(b&127)<<n
   if b<128:yield v;v=n=0
   else:n+=7
  assert n==0
 it=iter(ints());s=0
 for sh in it:
  absolute,rem=divmod(sh,2187);assert rem==0
  n=next(it); key=0
  for _ in range(n):
   key+=next(it)
   if key in by:by[key].add(absolute)
  s+=n
 assert s==rootsdoc['directed_pairs']
 knownkeys=sorted({norm(d,t) for d,t in known.items() if t})
 owners=sorted(by);p={v:i for i,v in enumerate(owners)}
 with (here/'signed-families.txt').open('w') as o:
  print(len(owners),file=o)
  for k in owners: print(k,len(by[k]),*(I[a] for a in sorted(by[k])),file=o)
  print(len(knownkeys),*(p[k] for k in knownkeys),file=o)
  print(len(native),file=o)
  for i,(h,q,opts) in sorted(native.items()):print(i,h,q,len(opts),*(p[k] for v in opts for k in v),file=o)
 raw=(here/'signed-families.txt').read_bytes()
 summary={'sample':323,'condition':'D112=1637','native_marks':len(native),'signed_options':sum(len(opts) for h,q,opts in native.values()),'families':len(owners),'original_required_long_families':len(knownkeys),
  'companion_pairs':rootsdoc['distinct_unordered_pairs'],'signed_mask_sha256':src['raw_sha256'],'family_corpus_sha256':rootsdoc['canonical_root_count_list_sha256'],'physical_axes_order_sha256':hashlib.sha256(lines[0].encode()).hexdigest(),
  'raw_sha256':hashlib.sha256(raw).hexdigest(),'format':'ASCII whitespace: nFamilies; each family (canonical long key, count, indices of incompatible short axes); nFixed then its 0-based family IDs; nRows; each row (original stable mark ID,host,quad,nOptions, three 0-based family IDs per option). Short axis index order is the 1093 canonical physical directions in full-unpointed.txt. Fixed root count excludes the explicitly marked short axes.'}
 (here/'signed-family-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
 print(summary['raw_sha256'],flush=True)
if __name__=='__main__':main()
