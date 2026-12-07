#!/usr/bin/env python3
from pathlib import Path
import gzip,json,hashlib
d=Path(__file__).resolve().parent
b=(d/'network-receipts.json.gz').read_bytes()
assert hashlib.sha256(b).hexdigest()=='585790d628c2c6637b562a4441a3f908beb0d877e4da58f9de6f602f4da94a48'
for name,s in json.loads(gzip.decompress(b)).items():
    p=d/name
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(s.encode())
print('Exact local GET plan and all seven transport-failure records restored; no HTTP response or clearance was received.')
