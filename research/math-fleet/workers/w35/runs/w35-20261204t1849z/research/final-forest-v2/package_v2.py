"""Construct the versioned V2 source ledger from V1 and explicitly frozen replacement components."""
from pathlib import Path
from hashlib import sha256
import json
V=Path(__file__).resolve().parent
W=V.parent
old=W/'final-forest-v1'
p=json.loads((old/'inputs.json').read_text())
delta=json.loads((V/'revisions.json').read_text())
def sh(b):return sha256(b).hexdigest()
assert sh((old/'inputs.json').read_bytes())==delta['v1_inputs_sha256']
changes=[]
for row in p['inputs']:
 if row['role'] not in delta['components']:continue
 c=delta['components'][row['role']]
 assert row['sha256']==c['before']
 new=(W/c['path']).read_bytes()
 assert sh(new)==c['after'] and len(new)==c['bytes']
 changes.append(row['role']);row.update(path=c['path'],bytes=len(new),sha256=sh(new))
assert set(changes)==set(delta['components']) and len(changes)==len(delta['components'])
(V/'inputs.json').write_text(json.dumps(p,indent=2)+'\n')
