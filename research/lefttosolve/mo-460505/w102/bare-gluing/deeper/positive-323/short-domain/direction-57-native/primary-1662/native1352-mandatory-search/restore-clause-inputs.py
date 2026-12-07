#!/usr/bin/env python3
import hashlib,json,sys,urllib.request
from pathlib import Path
here=Path(__file__).parent
sources=json.loads((here/'clause-inputs.json').read_text())
dest=Path(sys.argv[1]);dest.mkdir(parents=True,exist_ok=True)
for name,entry in sources.items():
    path=dest/(name+'.json')
    if path.exists() and hashlib.sha256(path.read_bytes()).hexdigest()==entry['sha256']:
        continue
    address='https://raw.githubusercontent.com/tharunekam/math-work/'+entry['commit']+'/'+entry['path']
    with urllib.request.urlopen(address,timeout=90) as stream:
        raw=stream.read()
    if len(raw)!=entry['bytes'] or hashlib.sha256(raw).hexdigest()!=entry['sha256']:
        raise ValueError('unexpected immutable source bytes for '+name)
    path.write_bytes(raw)

