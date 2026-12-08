"""Collect a verified leaf's exact source text for a single downstream commit."""
import hashlib
import json
from pathlib import Path
import sys

name=sys.argv[1]
if not (name.isdecimal() or name=='common' or name.startswith(('join-','range-')) and all(x.isdecimal() for x in name.split('-')[1:])):
    raise ValueError('invalid receipt name')
root=Path(__file__).resolve().parent
path=root/'public-receipts'/(name+'.json')
raw=path.read_text()
doc=json.loads(raw)
modules=doc if isinstance(doc,list) else doc['modules']
out={'public-receipts/'+name+'.json':raw}
for m in modules:
    assert m['exit_code']==0
    mod=m['module']
    assert mod.isidentifier()
    text=(Path('/tmp/w47-public30m')/(mod+'.lean')).read_text()
    assert hashlib.sha256(text.encode()).hexdigest()==m['source_sha256']
    out['public/'+mod+'.lean']=text
print(json.dumps(out,ensure_ascii=False))
