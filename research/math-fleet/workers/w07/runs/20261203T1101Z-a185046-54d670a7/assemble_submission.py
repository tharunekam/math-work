#!/usr/bin/env python3
"""Reconstruct the exact A185046 R2 H1 submission from hash-pinned parts."""
from pathlib import Path
import hashlib, json
root=Path(__file__).resolve().parent
manifest=root/'dense/production503/config.json'
assert hashlib.sha256(manifest.read_bytes()).hexdigest()=='4786a65f6d5bbf7e8fa8e9764ef342859735a85acf40f28bdd9e331002feabac'
parts=[]
for row in json.loads(manifest.read_text())['full_parts']:
    data=(root/row['name']).read_bytes()
    assert len(data)==row['bytes'] and hashlib.sha256(data).hexdigest()==row['sha256'],row['name']
    parts.append(data)
data=b'import OMAReductions.R_oeis_a185046_R2\n\n'+b'\n\n'.join(parts)
assert len(data)==488580
assert hashlib.sha256(data).hexdigest()=='a6efbeb54e639be659b9a30ac510c48038b6364e783c4a06c2ecb9d2c2fa37e9'
output=root/'proofs/oeis-a185046.R2.H1.lean'
output.parent.mkdir(exist_ok=True)
if output.exists(): assert output.read_bytes()==data,'Existing candidate differs; refuse overwrite'
else: output.write_bytes(data)
print(json.dumps({'source':str(output),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}))
