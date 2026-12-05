"""Reproduce the certified reductions of the shared historical parent with the native ordinal generator."""
from pathlib import Path
import json,subprocess,sys
here=Path(__file__).resolve().parent
src=here.parent/'regional-first-four/joint-weaker-parent.json'
core=json.loads(src.read_bytes())['strict_guard'];assert len(core)==19
target=here/'negative-flips';target.mkdir(exist_ok=True)
pairs=[(230,23183),(242,53454),(239,83441),(257,88385),(234,40895),(260,145935)]
manifest=[]
for v,n in pairs:
 assert -v in core
 q=dict(id='flip'+str(v),guard=[v if x==-v else x for x in core],original_nodes=n)
 tmp=target/('request'+str(v)+'.json');tmp.write_text(json.dumps(q))
 rec=target/(q['id']+'.json')
 if not rec.exists():subprocess.run([sys.executable,str(here/'native_branch.py'),str(tmp),'100',str(target)],check=True)
 r=json.loads(rec.read_bytes());assert r['exit']==20 and r['replay']['nodes']==n
 core.remove(-v);manifest.append(dict(old_literal=-v,signed_guard=q['guard'],record=rec.name,raw_sha256=r['raw_sha256'],words=n))
 (target/'current.json').write_text(json.dumps(dict(source='joint-weaker-parent.json',initial=19,now=core,manifest=manifest),indent=2)+'\n')
print('Source-bound parent now',len(core),core,flush=True)
