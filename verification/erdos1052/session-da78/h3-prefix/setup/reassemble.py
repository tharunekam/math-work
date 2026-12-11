#!/usr/bin/env python3
"""Reassemble the exact GitHub setup ZIP. Never overwrite an existing output."""
import json,hashlib,sys
from pathlib import Path
if not __debug__: raise SystemExit("Run without -O")
root=Path(__file__).resolve().parent
manifest=json.loads((root/'parts.json').read_text())
assert [row['index'] for row in manifest]==list(range(17))
parts=[]
for row in manifest:
    path=root/Path(row['path']).name
    data=path.read_bytes()
    assert len(data)==row['size'] and hashlib.sha256(data).hexdigest()==row['sha256'],path
    assert hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==row['blob'],path
    parts.append(data)
data=b''.join(parts)
meta=json.loads((root/'metadata.json').read_text())
assert len(data)==meta['size_in_bytes']==16890377
assert hashlib.sha256(data).hexdigest()==meta['digest'].split(':')[1]=='7743e3333508056373c8ac9806647acdbb7fc2b9bd95ea9a31d64ee00bd1d5c0'
out=Path(sys.argv[1])
with out.open('xb') as f: f.write(data)
print(out,len(data),meta['digest'])
