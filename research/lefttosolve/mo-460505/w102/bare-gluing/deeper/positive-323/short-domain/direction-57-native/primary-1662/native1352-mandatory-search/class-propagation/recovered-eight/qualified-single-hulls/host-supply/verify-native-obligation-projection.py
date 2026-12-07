"""Reconstruct the 531-root implication, native-row, and projective-line support deductions from physical input tables."""
import argparse,base64,collections,functools,hashlib,json,struct,zlib
from pathlib import Path
Q=2187
def doc(p):return json.loads(p.read_bytes())
def sha(x):return hashlib.sha256(x).hexdigest()
def raw(s):return zlib.decompress(base64.b64decode(s))
def occupied(b,i):return bool((b[i//8]>>(i%8))&1)
@functools.lru_cache(maxsize=180000)
def add(x,y):return sum(p*((x//p+y//p)%3) for p in (1,3,9,27,81,243,729))
op=[add(x,x) for x in range(Q)];rep=[min(x,op[x]) for x in range(Q)]
def orbit(d,t):return {rep[d],rep[add(d,t)],rep[add(d,op[t])]}
def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for s in ('geometry','bank','base','certificate','outcome','receipt'):ap.add_argument(s,type=Path)
 a=ap.parse_args();b=doc(a.base);c=doc(a.certificate);v=doc(a.outcome);h=a.geometry/'host-supply';ss=h/'global-short'
 mask=bytearray(raw(b['bitmask_zlib_base64']));native=bytearray(raw(b['native_zlib_base64']))
 assert sha(mask)==v['source_signed']==c['frozen_signed'] and sha(native)==v['source_native']==c['frozen_native']
 waves=v['waves'];assert len(waves)==3 and all(not w['retired' if i!=1 else 'negatives'] for i,w in enumerate(waves))
 init=set(c['signed_keys']);initials=waves[0]['negatives']
 assert {int(k) for k in initials}==init and all(u==['domain_exhaustion'] for u in initials.values())
 g=collections.defaultdict(set)
 for j in (doc(h/'exact/single-space-implications.json'),doc(ss/'host-supply/single-space-implications.json')):
  buf=raw(j['implication_pairs_LE32_zlib_base64']);assert sha(buf)==j['implication_pairs_LE32_sha256']
  for x,y in struct.iter_unpack('<II',buf):g[x].add(y)
 for k,ys in doc(ss/'translated-intersections.json')['additional_implications_for_unexcluded_shorts'].items():g[int(k)].update(ys)
 for fn,field,fmt in [('wing-short','raw_records_base64','<IB9H'),('wing-long','records_base64','<IIB4HB')]:
  j=doc(a.geometry/(fn+'.json'));buf=base64.b64decode(j[field]);assert sha(buf)==j['raw_sha256']
  for row in struct.iter_unpack(fmt,buf):g[row[0]].update([row[1]] if fn=='wing-long' else [s*Q for s in row[6:10]])
 def close(vals):
  q=list(vals);r=set(q)
  while q:
   k=q.pop()
   for y in g.get(k,()):
    if y not in r:r.add(y);q.append(y)
  return r
 facts=lambda rows:{min(orbit(d,t))*Q+t for d,t in rows}
 fixed=close(facts([tuple(map(int,ln.split())) for ln in (a.geometry/'known.tsv').read_bytes().splitlines()]))
 target={int(k):reason for k,reason in waves[2]['negatives'].items()}
 carriers=collections.defaultdict(lambda:collections.defaultdict(set));lost={}
 data=a.bank.read_bytes();assert sha(data)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
 for m,i,*ds in struct.iter_unpack('<BH26H',data):
  serial=8192*m+i
  if not occupied(native,serial):continue
  table=set(zip(ds[::2],ds[1::2]));own=facts(table);seen=fixed|close(own)
  for k in own&target.keys():carriers[k][m].add(i)
  banned=seen&init
  if banned:lost[serial]=banned
 earlier=waves[1]['retired'];assert set(lost)==set(map(int,earlier))
 assert all(reason[0]=='required_forbidden' and reason[1] in lost[int(k)] for k,reason in earlier.items())
 for i in lost:native[i//8]^=1<<(i%8)
 orig=dict(tuple(map(int,ln.split())) for ln in (a.geometry.parent/'classes/bare.txt').read_bytes().splitlines())
 marks=doc(a.geometry/'all-native-meeting-lines.json')['native_marks']
 for k,(tag,m,ids) in target.items():
  assert tag=='native_support' and k%Q
  native_signed=marks[str(m)]['original_signed_cells'];t=native_signed[0][1]
  axes={rep[t]}|{d for d,x in native_signed if orig[d]==x==t};assert len(axes)==4
  d,s=divmod(k,Q);assert axes & (orbit(d,s)|{rep[s]})
  own=carriers[k][m];assert own and own==set(ids) and all(8192*m+i in lost for i in own)
 assert set(v['extra_signed'])==init|target.keys() and set(v['retired_native_ids'])==set(lost)
 for k in v['extra_signed']:
  d,t=divmod(k,Q);o=orbit(d,t);assert min(o)==d
  for u in o:
   i=u*Q+t;assert not occupied(mask,i);mask[i//8]|=1<<(i%8)
 assert mask==raw(v['bitmask_zlib_base64']) and native==raw(v['native_zlib_base64'])
 receipt=dict(case='Native 7#1352',signed_sha256=sha(mask),native_sha256=sha(native),physical_domain_signs=len(init),physically_excluded_short=[k//Q for k in init if k%Q==0],unsupported_long=len(target),retired=len(lost),retired_needing_implication=0,conditional_total=sum(x.bit_count() for x in mask),remaining=sum(x.bit_count() for x in native))
 del receipt['retired_needing_implication']
 a.receipt.write_text(json.dumps(receipt,separators=(',',':'))+'\n');print(receipt)
if __name__=='__main__':main()
