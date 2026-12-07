import base64,zlib,json,hashlib,itertools,collections
from pathlib import Path
from importlib.machinery import SourceFileLoader
b=Path(__file__).resolve().parent
g=SourceFileLoader('g',str(b/'project-boundary.py')).load_module();N=g.N
old=(b.parent/'classes/physical.u8').read_bytes();new=(b/'physical-1352-saturated.u8').read_bytes()
assert len(new)==len(old)==N*3481 and all(x==y or not x for x,y in zip(old,new))
known=dict(tuple(map(int,l.split()))for l in (b/'known.tsv').read_bytes().splitlines())
doc=json.loads((b/'wings-qualified.json').read_bytes());before=zlib.decompress(base64.b64decode(doc['mask_zlib_base64']));assert g.digest(before)==doc['mask_sha256']
bm=bytearray(before); finals={};counts=collections.Counter(); reqs=0
for i in range(3481):
 f=new[i*N:(i+1)*N]; o=old[i*N:(i+1)*N];pos=[x for x,v in enumerate(f) if v==1];ext=[x for x,(a,c)in enumerate(zip(o,f))if a==0 and c==2]
 if not ext:continue
 for x,y in itertools.combinations(pos,2):
  d=g.rep[g.add(x,g.neg[y])];xy=g.add(x,y)
  for z in ext:
   reqs+=1;t=g.add(xy,z);arms=sorted({d,g.rep[g.add(d,t)],g.rep[g.add(d,g.neg[t])]})
   if 0 in arms or (t and len(arms)!=3):continue
   if any(u in known and known[u]!=t for u in arms):continue
   if any(g.masked(before,N*u+t) for u in arms):continue
   k=N*arms[0]+t
   if k not in finals:
    finals[k]=[k,i,x,y,z,arms]
    for u in arms:h=N*u+t;bm[h//8]|=1<<(h%8)
data=list(finals[k] for k in sorted(finals));raw=json.dumps(data,separators=(',',':')).encode()
out=dict(condition='D393=1865, no second native row fixed',old_status=g.digest(old),new_status=g.digest(new),before=doc['mask_sha256'],after=g.digest(bm),before_cells=doc['signed_cells'],after_cells=sum(x.bit_count() for x in bm),new_signed_families=len(data),new_short_families=sum(k%N==0 for k in finals),exterior_pair_placements=reqs,records_sha256=g.digest(raw),records_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode(),mask_zlib_base64=base64.b64encode(zlib.compress(bm,9)).decode())
(b/'new-exterior-signed.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
sels=json.loads((b/'15-native-boundary.json').read_bytes())['alternatives']
print({k:v for k,v in out.items()if 'base64' not in k});print('direct root rows hit',[(r['id'],sorted(set(r['keys'])&set(finals)))for r in sels if set(r['keys'])&set(finals)])
