"""Record a reproducible prefix of passing prime-17 chunks and their exact Lean sources."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('count',type=int)
parser.add_argument('action',choices=['pack','restore','verify'])
args=parser.parse_args()
root=Path(__file__).resolve().parent
planpath=root/'prime17/plan.json'
plan=json.loads(planpath.read_text())
assert 0<args.count<=len(plan['chunks'])
entries=plan['chunks'][:args.count]
out=root/'prime17'/f'kernel_{args.count:03d}.jsonl.gz.b64'
sha=lambda v:hashlib.sha256(v).hexdigest()
if args.action=='pack':
    rows=[]
    for c in entries:
        name=c['module']
        src=(root/'prime17/data'/(name+'.lean')).read_bytes()
        raw=(root/'prime17/receipts'/(name+'.json')).read_bytes()
        receipt=json.loads(raw);command=receipt['command']
        assert sha(src)==c['sha256']==command['source_sha256']
        assert receipt['status']=='PASS' and command['exit_status']==0 and not command['timed_out']
        assert command['source_unchanged_during_compile'] and not command['forbidden_tokens_outside_comments'] and not receipt['unapproved_axioms']
        assert receipt['real_nodes']==c['nodes'] and receipt['holes']==c['cuts']
        assert receipt['source_binding']['plan_sha256']==sha(planpath.read_bytes())
        assert receipt['source_binding']['driver_sha256']==sha((root/'check_large_sibling.py').read_bytes())
        assert receipt['source_binding']['generator_sha256']==sha((root/'build_large_sibling.py').read_bytes())
        rows.append({'module':name,'source':src.decode(),'source_sha256':sha(src),'receipt':raw.decode(),'receipt_sha256':sha(raw)})
    content=''.join(json.dumps(r,separators=(',',':'))+'\n' for r in rows).encode()
    out.write_bytes(base64.encodebytes(gzip.compress(content,compresslevel=9,mtime=0)))
rows=list(map(json.loads,gzip.decompress(base64.b64decode(out.read_bytes())).splitlines()))
assert [r['module'] for r in rows]==[c['module'] for c in entries]
for c,r in zip(entries,rows):
    for key,folder,suffix in [('source','data','.lean'),('receipt','receipts','.json')]:
        data=r[key].encode()
        assert sha(data)==r[key+'_sha256']
        path=root/'prime17'/folder/(c['module']+suffix)
        if args.action=='restore':
            if path.exists() and path.read_bytes()!=data:raise FileExistsError(path)
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(data)
        else:assert path.read_bytes()==data
print(len(entries),sum(c['nodes'] for c in entries),sha(out.read_bytes()),out.stat().st_size)
