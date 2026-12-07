"""Cold original-coordinate check of the first unconditional-on-secondary-mark projection under 7#1352."""
import argparse,base64,collections,hashlib,json,struct,zlib
from pathlib import Path
N=2187
def add(a,b):return sum(p*((a//p+b//p)%3) for p in (1,3,9,27,81,243,729))
def digest(b):return hashlib.sha256(b).hexdigest()
def doc(p):return json.loads(p.read_bytes())
def un(s):return zlib.decompress(base64.b64decode(s))
def lights(b):return {i*8+j for i,v in enumerate(b) for j in range(8) if v>>j&1}
def main():
 p=argparse.ArgumentParser(description=__doc__)
 for n in ('geometry','bank','report','receipt'):p.add_argument(n,type=Path)
 a=p.parse_args();hs=a.geometry/'host-supply';w=hs/'global-short';d=doc(a.report);prior=doc(w/'horn-projection.json')
 old=lights(un(prior['native_zlib_base64']));new=lights(un(d['native_zlib_base64']))
 assert len(old)==16156 and len(new)==d['native_remaining'] and old>=new
 pk=doc(w/'clause-horn-independent.json')
 physical={r['root'] for r in pk['conditional_results'] if r['kind']=='native'}
 initial_signs={r['root'] for r in pk['conditional_results'] if r['kind']=='signed'}
 companion=doc(w/'short-companions/projection-independent.json')
 for label,v in companion['all_signed_physical_witnesses'].items():
  if label.startswith('s'):initial_signs.add(int(label[1:]))
  else:physical.add(int(label[1:]))
 soft=physical.copy();permark={};num=edges=0
 for m,expected in d['input_marks'].items():
  path=hs/'global-native-all'/f'mark-{int(m):02}.json';assert digest(path.read_bytes())==expected
  cert=doc(path);assert digest(un(cert['raw_outcomes_zlib_base64']))==cert['raw_outcomes_sha256']
  neg=set(map(int,cert['verified_obstructions']));assert {ix//8192 for ix in neg}<={int(m)}
  permark[int(m)]=sorted(neg&old);soft.update(neg&old);num+=cert['all_cases'];edges+=cert['counts'].get('verified_links',0)
 assert old-new==soft
 coordinate=doc(a.geometry/'all-native-meeting-lines.json')['native_marks']
 orig=dict(tuple(map(int,l.split())) for l in (a.geometry.parent/'classes/bare.txt').read_bytes().splitlines())
 inv=lambda x:add(x,x);canon=lambda x:min(x,inv(x))
 def cells(k):
  d,t=divmod(k,N);arms={d,canon(add(d,t)),canon(add(d,inv(t)))};assert min(arms)==d and len(arms)==3
  return {(d,t) for d in arms}
 proposed=set(d['extra_signed']);assert initial_signs<=proposed
 targets={p:k for k in proposed for p in cells(k)};assert len(targets)==3*len(proposed)
 owners=collections.defaultdict(lambda:collections.defaultdict(set))
 raw=a.bank.read_bytes();assert digest(raw)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
 for m,j,*xy in struct.iter_unpack('<BH26H',raw):
  ix=m*8192+j
  if ix not in old:continue
  table=set(zip(xy[::2],xy[1::2]))
  for k in {targets[p] for p in table if p in targets}:
   assert cells(k)<=table
   owners[k][m].add(ix)
 all_stages=d['stage_proofs'];assert len(all_stages)==1
 extra={int(k):v for k,v in all_stages[0]['unsupported_longs'].items()};assert set(extra)==proposed-initial_signs
 for k,(m,listed) in extra.items():
  d0,t=divmod(k,N);axes={d for d,t in cells(k)}|{canon(t)}
  v=coordinate[str(m)];assert len(v['original_signed_cells'])==3
  origsigned=v['original_signed_cells'];t0=origsigned[0][1]
  special={canon(t0)}
  for axis,x in origsigned:assert orig[axis]==x==t0;special.add(axis)
  assert len(special)==4 and special==set(v['support']) and special&axes
  before=owners[k][m];assert before and before<=soft and {i%8192 for i in before}==set(listed)
 oldmask=bytearray(un(prior['bitmask_zlib_base64']))
 for d0,t in targets:
  i=N*d0+t;assert oldmask[i//8]>>(i%8)&1==0;oldmask[i//8]|=1<<(i%8)
 assert bytes(oldmask)==un(d['bitmask_zlib_base64']) and digest(oldmask)==d['bitmask_sha256']
 result=dict(conditional_base='native 7#1352',raw_native_cases=num,replayed_certificate_links=edges,known_former_native_identifiers=len(old),direct_original_conjunction_or_model_proof_hypotheses=len(soft),conditional_native_survivors=len(new),verified_extra_long_families=len(proposed),last_native_families=len(extra),last_carrier_ids=sum(len(v[1]) for v in extra.values()),all_held_mark19_remain=all(i in new for i in old if i//8192==19),signed_sha256=digest(oldmask),unconditional_bare_signed_increment=0,per_mark_direct_physical_losses_in_prior=permark)
 assert result['all_held_mark19_remain'];a.receipt.write_text(json.dumps(result,separators=(',',':'))+'\n');print(num,edges,len(soft),len(extra),digest(oldmask))
if __name__=='__main__':main()
