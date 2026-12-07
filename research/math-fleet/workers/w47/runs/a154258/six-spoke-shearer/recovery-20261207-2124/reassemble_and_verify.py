#!/usr/bin/env python3
# Reassemble exact historical recovery packet; no network dependencies.
from pathlib import Path
import gzip, json, hashlib, subprocess, sys
d=Path(__file__).resolve().parent
def sha(b): return hashlib.sha256(b).hexdigest()
m=json.loads((d/'manifest.json').read_text())
def decode(n,expected):
    b=(d/n).read_bytes()
    assert sha(b)==expected,n
    return gzip.decompress(b)
for n,digest in [('reconstructed-run16b-model.json','76d265f530c5431e4318acf842bb1ea0d6c87dd45d5470c3c0893b2048794e4c'),('reconstructed-run16b-replay.py','363ff7b72458065080240a6deaeb276cffb6feee3ac13926eee44cedae0bda97')]:
    b=decode(n+'.gz',digest)
    assert sha(b)==m[n],n
    (d/n).write_bytes(b)
for n,s in json.loads(decode('factor-certificates.json.gz','3aaf9b2a1c6fdb192fa96dc356270280cb8ace05c0fc16166ffb7d5ded48e800')).items():
    b=s.encode()
    assert sha(b)==m[n],n
    (d/n).write_bytes(b)
for n,h in m.items(): assert sha((d/n).read_bytes())==h,n
print('All recovered files match original SHA-256 manifest')
subprocess.run([sys.executable,'verify_all_factors.py'],cwd=d,check=True)
p=subprocess.run([sys.executable,'reconstructed-run16b-replay.py','run16b-pair-split-census-0-14.json'],cwd=d,check=True,capture_output=True)
assert p.stdout==(d/'fresh-replay.log').read_bytes()
print(p.stdout.decode(),end='')
