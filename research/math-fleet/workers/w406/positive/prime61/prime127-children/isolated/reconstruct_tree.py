"""Reconstruct the exact 8,023-node original numerical certificate before selecting the block size."""
from pathlib import Path
import hashlib
import subprocess
import json

here=Path(__file__).resolve().parent
src=here.parent/'build-prime257.mjs'
body=src.read_text()
marker='const {blocks,blockName,rendered}=renderCuts(map.get(key(target.state)),tree.count,64,'
assert marker in body
body=body[:body.index(marker)]+"""const root = map.get(key(target.state));
if(tree.count!==8023 || priced!==5887 || tree.term!==2136 || edges!==8022)throw Error('unexpected previous tree');
fs.writeFileSync(resultPath, JSON.stringify(root, (_,v)=>typeof v === 'bigint' ? v.toString() : v));
console.log(JSON.stringify({count:tree.count,priced,terminal:tree.term,edges,source:sha256(originalSource),metrics:arithmetic.metrics}));
"""
body=body.replace("import {renderCuts} from './typed-cuts.mjs';",'')
temp=here/'replay257.mjs';temp.write_text(body)
def blob(data):return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()
candidates=[p for p in here.parent.glob('*.lean') if blob(p.read_bytes())=='9ed4ba544abde07465657e57f67f2b29531644fa']
assert len(candidates)==1
command=['node',str(temp),str(here.parent/'prime281'),str(here.parent/'prime281/repo'),str(candidates[0]),str(here/'tree.json')]
r=subprocess.run(command,text=True,capture_output=True)
if r.returncode:raise ValueError(r.stderr)
out=json.loads(r.stdout)
d=(here/'tree.json').read_bytes()
out.update({'tree_bytes':len(d),'tree_sha256':hashlib.sha256(d).hexdigest(),'original_checker_blob':'a5fb63d175a5f481671d64f29d08222b4b64a612'})
(here/'tree-replay.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
