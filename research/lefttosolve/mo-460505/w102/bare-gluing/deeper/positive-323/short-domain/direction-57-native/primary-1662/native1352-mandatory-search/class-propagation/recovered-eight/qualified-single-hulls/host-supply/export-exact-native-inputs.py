"""Materialize signed native tables and 36 physical support lines for a conditional host sweep."""
import base64,hashlib,json,struct,sys,zlib
from pathlib import Path
dest,mask_path,native_path,marks_path,models=map(Path,sys.argv[1:]);dest.mkdir(parents=True,exist_ok=True)
def decode(path,field):
    r=json.loads(path.read_bytes());v=zlib.decompress(base64.b64decode(r[field+'_zlib_base64'],validate=True));assert hashlib.sha256(v).hexdigest()==r[field+'_sha256'];return v
mask=decode(mask_path,'bitmask');roster=decode(native_path,'native');(dest/'input.bin').write_bytes(mask)
marks=json.loads(marks_path.read_bytes())['native_marks']
(dest/'marks.tsv').write_text(''.join(' '.join(map(str,[i,*marks[str(i)]['support']]))+'\n' for i in range(36)))
hit=lambda r,k:(r[k>>3]>>(k%8))&1
lines=[];removed=[]
for s,j,*cells in struct.iter_unpack('<BH26H',models.read_bytes()):
    if not hit(roster,8192*s+j):continue
    bad=[(d,t) for d,t in zip(cells[::2],cells[1::2]) if hit(mask,d*2187+t)]
    if bad:removed.append([s,j,bad])
    else:lines.append(' '.join(map(str,[s,j,*cells]))+'\n')
assert len(lines)+len(removed)==sum(v.bit_count() for v in roster)
(dest/'rows.tsv').write_text(''.join(lines));print('available',len(lines),'removed',len(removed))
