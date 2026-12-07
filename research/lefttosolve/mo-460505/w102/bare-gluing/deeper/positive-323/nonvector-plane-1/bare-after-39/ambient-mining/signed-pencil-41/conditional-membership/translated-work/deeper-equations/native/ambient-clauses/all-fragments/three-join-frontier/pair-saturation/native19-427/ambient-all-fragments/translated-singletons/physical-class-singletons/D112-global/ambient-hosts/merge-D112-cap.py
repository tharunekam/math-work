"""Merge the newly verified bare D765 exclusion and the unsplit short-cap cuts."""
import base64
import hashlib
import json
from itertools import combinations
from pathlib import Path
import sys
import zlib

ambient,bare,root_spec,out=map(Path,sys.argv[1:])
a=json.loads(ambient.read_text());b=json.loads(bare.read_text())
def unpack(j):
    data=zlib.decompress(base64.b64decode(j['bitmask_zlib_base64']))
    assert hashlib.sha256(data).hexdigest()==j['bitmask_sha256']
    return data
old=unpack(a);bare_mask=unpack(b)
assert hashlib.sha256(old).hexdigest()=='5ed5aad905d3002b10d0ec1eb2aa81e18c4dc2f73d02b40b40defa4b434aa375'
assert hashlib.sha256(bare_mask).hexdigest()=='9dc65a7fb2ee42f23a9cc0e60106d80c95f9df6a8372629ea2b2d978f43a2a53'
mask=bytearray(x|y for x,y in zip(old,bare_mask))
D=dict(tuple(map(int,l.split())) for l in root_spec.read_text().splitlines())
def join(x,y):
    return sum(((x//p+y//p)%3)*p for p in [1,3,9,27,81,243,729])
def rep(x):
    return min(x,join(x,x))
shorts=[x for x,v in D.items() if not v]
new=[]
for x,y in combinations(shorts,2):
    for z in (rep(join(x,y)),rep(join(x,join(y,y)))):
        i=z*2187
        assert z not in shorts
        if z in D or mask[i//8]&(1<<(i%8)):continue
        new.append([z,x,y]);mask[i//8]|=1<<(i%8)
tot=sum(v.bit_count() for v in mask)
result=dict(condition='original regular specimen 323, D112=1637',
            prior_ambient_master='508ef0f3c371a10f08e3296f6a906c8957cd0120',
            prior_bare_master='493138359747d68c51d274b5ec1b7ba457a11a71',
            conditional_shorts=shorts,cap_contradictions=new,conditional_signed_cells=tot,
            bare_additions=sum((x&~y).bit_count() for x,y in zip(bare_mask,old)),
            uncompressed_bytes=len(mask),bitmask_sha256=hashlib.sha256(mask).hexdigest(),
            bitmask_zlib_base64=base64.b64encode(zlib.compress(mask,9)).decode())
out.write_text(json.dumps(result,separators=(',',':'))+'\n')
print({k:v for k,v in result.items() if k!='bitmask_zlib_base64'})
