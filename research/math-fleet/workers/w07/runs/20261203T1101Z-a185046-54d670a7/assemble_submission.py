#!/usr/bin/env python3
"""Reconstruct the exact A185046 R2 H1 submission from hash-pinned parts."""
from pathlib import Path
import hashlib, json
root=Path(__file__).resolve().parent
manifest=root/'dense/production503-v2/config.json'
assert hashlib.sha256(manifest.read_bytes()).hexdigest()=='ab60af933876c2b0a1bdf4c9d40fca70460922f043792dd44b615f74f913f802'
parts=[]
for row in json.loads(manifest.read_text())['full_parts']:
    data=(root/row['name']).read_bytes()
    assert len(data)==row['bytes'] and hashlib.sha256(data).hexdigest()==row['sha256'],row['name']
    parts.append(data)
data=b'import OMAReductions.R_oeis_a185046_R2\n\n'+b'\n\n'.join(parts)
assert len(data)==517401
assert hashlib.sha256(data).hexdigest()=='4535598237ea1a2218f49ce1f3cd975b31838bd7a303688f2cd63e8b57b9cb0e'
output=root/'proofs/oeis-a185046.R2.H1.lean'
output.parent.mkdir(exist_ok=True)
if output.exists(): assert output.read_bytes()==data,'Existing candidate differs; refuse overwrite'
else: output.write_bytes(data)
print(json.dumps({'source':str(output),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}))
