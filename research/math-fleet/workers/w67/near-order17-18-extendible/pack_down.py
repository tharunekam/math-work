"""Strip redundant canonical masks from the checked one-edge-deletion records.
The remaining source, removed triple, complete relabelling and optimal-deletion
multiplicity reconstruct every canonical mask without any isomorphism library.
"""
import argparse,base64,gzip,hashlib,json,math
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('root',type=Path);a=p.parse_args();r=json.loads((a.root/'receipt.json').read_bytes())
n=r['n'];w=(math.comb(n,3)+7)//8;period=r['witness_record_bytes'];raw=gzip.decompress((a.root/'all.bin.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()==r['raw_sha256'] and len(raw)==period*r['classes']
h=hashlib.sha256();parts=[];chunk=40000
for first in range(0,r['classes'],chunk):
    stop=min(first+chunk,r['classes'])
    handles=bytearray();index=first*period
    for _ in range(first,stop):
        h.update(raw[index:index+w]);handles.extend(raw[index+w:index+period]);index+=period
    z=gzip.compress(handles,mtime=0);path=a.root/f'handles-{first:06d}.gz';path.write_bytes(z)
    encoded=base64.b64encode(z);path.with_suffix('.b64').write_bytes(encoded)
    parts.append({'first':first,'past_last':stop,'file':path.name,'raw_sha256':hashlib.sha256(handles).hexdigest(),'gzip_sha256':hashlib.sha256(z).hexdigest(),'gzip_bytes':len(z),'base64_bytes':len(encoded)})
meta={'n':n,'classes':r['classes'],'raw_sorted_mask_sha256':h.hexdigest(),'raw_bytes_per_mask':w,'bytes_per_handle':period-w,'parts':parts}
(a.root/'handles.json').write_text(json.dumps(meta,indent=2)+'\n')
print(json.dumps(meta))
