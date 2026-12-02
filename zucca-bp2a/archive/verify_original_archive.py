#!/usr/bin/env python3
"""Verify and optionally extract the untouched original archive when available."""
import argparse, hashlib, json, zipfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
ARCHIVE_SHA='d78d68ab6cfdb1b46be9214aa2009c84f5bcab6a1b8d29edfac25225728a8387'
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('archive',type=Path)
p.add_argument('--extract-to',type=Path)
a=p.parse_args()
raw=a.archive.read_bytes()
if len(raw)!=127391 or hashlib.sha256(raw).hexdigest()!=ARCHIVE_SHA: raise ValueError('Original archive SHA-256/size mismatch')
m=json.loads((HERE/'original_manifest.json').read_text())
with zipfile.ZipFile(a.archive) as z:
    names=z.namelist()
    expected={r['path'] for r in m['files']}
    if len(names)!=31 or set(names)!=expected|{'MANIFEST.json'}: raise ValueError('Unexpected archive members')
    if json.loads(z.read('MANIFEST.json'))!=m: raise ValueError('Original manifest differs from committed records')
    for row in m['files']:
        b=z.read(row['path'])
        if len(b)!=row['size_bytes'] or hashlib.sha256(b).hexdigest()!=row['sha256']: raise ValueError(row['path'])
    if a.extract_to:
        a.extract_to.mkdir(parents=True,exist_ok=False)
        for name in names:
            dest=a.extract_to/name
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(z.read(name))
print('PASS: archive SHA-256, exact member inventory, all 30 payload hashes and sizes')
