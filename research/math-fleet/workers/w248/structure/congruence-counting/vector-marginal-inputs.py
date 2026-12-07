"""Unpack original row-fiber archives and compile a deterministic collection of high-level signed tails."""
import base64
import gzip
import hashlib
import json
import sys
from pathlib import Path

by_level={}
for p in sorted(Path(sys.argv[1]).rglob('*.json')):
    if 'row-fiber' not in p.as_posix():continue
    obj=json.loads(p.read_text())
    if not isinstance(obj,dict) or not {'levels','sha256','gzip_base64'}<=obj.keys():continue
    raw=gzip.decompress(base64.b64decode(obj['gzip_base64']))
    assert hashlib.sha256(raw).hexdigest()==obj['sha256']
    for line in raw.splitlines():
        x=json.loads(line)
        if not isinstance(x,dict) or not {'n','signed','terminal'}<=x.keys():continue
        if 1024<=x['n']<=1200 or x['n'] in (1365,1785):
            row={s:x[s] for s in ('n','signed','terminal')}
            row['terminal']=sorted(row['terminal'])
            old=by_level.setdefault(x['n'],row)
            assert old==row
if not all(n in by_level for n in range(1025,1201)):raise ValueError('missing original archive')
for n in sorted(by_level):print(json.dumps(by_level[n],separators=(',',':')))
