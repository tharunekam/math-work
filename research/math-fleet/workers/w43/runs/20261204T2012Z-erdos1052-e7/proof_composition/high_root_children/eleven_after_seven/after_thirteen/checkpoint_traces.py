"""Round-trip the exact two search frontiers and three closed branches after 13."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path

root=Path(__file__).resolve().parent
source=root.parent/'continuations'
archive=root/'continuations.snapshot.jsonl.gz.b64'
parser=argparse.ArgumentParser()
parser.add_argument('action',choices=['pack','verify','restore'])
parser.add_argument('--dest',type=Path)
args=parser.parse_args()
primes=[17,19,29,31,43]
sha=lambda v:hashlib.sha256(v).hexdigest()
prefix=lambda p:f'5-7-11-13-{p}'
if args.action=='pack':
    records=[]
    for p in primes:
        d=source/prefix(p)
        state=json.loads((d/'checkpoint.json').read_text())
        assert state['initial_X']==[p,13,11,7,5,23,137,547]
        for s in state['sealed_chunks']:
            assert sha((d/'chunks'/s['file']).read_bytes())==s['sha256']
        for f in sorted(d.rglob('*')):
            if f.is_file():
                val=f.read_bytes()
                records.append({'path':str(f.relative_to(source)),'sha256':sha(val),'data':val.decode()})
    data=''.join(json.dumps(r,separators=(',',':'))+'\n' for r in records).encode()
    archive.write_bytes(base64.encodebytes(gzip.compress(data,compresslevel=9,mtime=0)))
rows=list(map(json.loads,gzip.decompress(base64.b64decode(archive.read_bytes())).splitlines()))
assert len({r['path'] for r in rows})==len(rows)
for r in rows:
    f=Path(r['path']);v=r['data'].encode()
    assert not f.is_absolute() and '..' not in f.parts and f.parts[0] in {prefix(p) for p in primes} and sha(v)==r['sha256']
    if args.action in ['pack','verify']:
        assert (source/f).read_bytes()==v
    else:
        if args.dest is None:raise ValueError('Pass a destination for restore')
        dest=args.dest/f
        if dest.exists() and dest.read_bytes()!=v:raise FileExistsError(dest)
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(v)
print(len(rows),sha(archive.read_bytes()),archive.stat().st_size)
