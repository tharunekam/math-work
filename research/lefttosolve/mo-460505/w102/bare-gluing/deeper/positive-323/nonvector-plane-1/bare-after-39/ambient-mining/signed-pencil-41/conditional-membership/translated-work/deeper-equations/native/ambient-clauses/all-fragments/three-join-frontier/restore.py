"""Restore the three-join proof archive to the original 64-fragment checker inputs."""
from hashlib import sha256
from pathlib import Path
import base64,json,struct,sys,zlib
here=Path(__file__).resolve().parent
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def read(path):return json.loads(path.read_text())
report=read(here/'all-three-pairs-audit.json')
data=bytearray()
for path in sorted(here.glob('physical-three-*.json')):
    piece=read(path);start,end=piece['first_record'],piece['past_last_record']
    assert start*52==len(data)
    raw=zlib.decompress(base64.b64decode(piece['zlib_base64'],validate=True))
    assert len(raw)==(end-start)*52 and sha256(raw).hexdigest()==piece['raw_sha256']
    data.extend(raw)
assert len(data)==506220 and sha256(data).hexdigest()==report['physical_records_sha256']=='094e5c4a0c3cd7dcf51642cc8e0aaef0aed847151e348035b6efb2c037a5ff7f'
offset=0
for first,past,count,_ in report['per_exterior_range']:
    size=52*count;(out/f'three-pairs-{first}-{past}.bin').write_bytes(data[offset:offset+size]);offset+=size
assert offset==len(data)
sizes=read(here/'signed-9735.json')
keys=zlib.decompress(base64.b64decode(sizes['zlib_base64'],validate=True))
assert sha256(keys).hexdigest()==sizes['raw_sha256'] and len(keys)==len(data)//52*12
for physical,encoded in zip(struct.iter_unpack('<4I18H',data),struct.iter_unpack('<III',keys)):
    assert tuple(sorted(set(physical[:3])))==tuple(x for x in encoded if x)
bitmap=zlib.decompress(base64.b64decode(report['residual_zlib_base64'],validate=True))
assert sha256(bitmap).hexdigest()==report['residual_sha256']=='b80f5c3669aaaad4b54dd9332211eb2a9cb9b13ce482c45856f06f75f1b9aeb7'
(out/'three-pairs-residual.bin').write_bytes(bitmap)
print('Restored 9735 exact three-join witnesses, 55 exterior-fragment ranges, and the 438548-pair residual.')
