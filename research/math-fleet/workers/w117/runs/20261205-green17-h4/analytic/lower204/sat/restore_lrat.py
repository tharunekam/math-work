from pathlib import Path
from hashlib import sha256
import argparse,json,lzma
ap=argparse.ArgumentParser()
ap.add_argument('output',type=Path)
args=ap.parse_args()
root=Path(__file__).resolve().parent
meta=json.loads((root/'archive.json').read_text())
h=sha256()
raw=0
z=lzma.LZMADecompressor()
total=sha256()
length=0
with args.output.open('wb') as dest:
    for part in meta['parts']:
        data=(root/part['path']).read_bytes()
        assert len(data)==part['bytes'] and sha256(data).hexdigest()==part['sha256']
        assert part['offset']==raw
        h.update(data); raw+=len(data)
        block=z.decompress(data);dest.write(block);total.update(block);length+=len(block)
assert z.eof and not z.unused_data
assert raw==meta['archive']['bytes'] and h.hexdigest()==meta['archive']['sha256']
assert length==meta['uncompressed']['bytes'] and total.hexdigest()==meta['uncompressed']['sha256']
print(length,total.hexdigest())
