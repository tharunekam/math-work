"""Remove additional negative premises only when the exact opposite branch is proved from original APs."""
from pathlib import Path
import json,subprocess,sys
here=Path(__file__).resolve().parent;out=here/'more-flips';out.mkdir(exist_ok=True);prev=json.loads((here/'negative-flips/current.json').read_bytes());core=prev['now'][:];steps=[]
for x in [263,248,238,223,198,208,213]:
 if -x not in core:continue
 rest=[v for v in core if v!=-x];guard=rest+[x];name='flip'+str(x);req=out/(name+'-request.json');req.write_text(json.dumps(dict(id=name,guard=guard)));record=out/(name+'.json')
 if not record.exists():subprocess.run([sys.executable,str(here/'native_branch.py'),str(req),'90',str(out)],check=True)
 r=json.loads(record.read_bytes());assert r['guard']==guard
 if r['exit']==20:
  core=rest;steps.append(dict(drop=-x,record=record.name,raw_sha256=r['raw_sha256'],words=r['replay']['nodes']));(out/'current.json').write_text(json.dumps(dict(original=prev['now'],now=core,steps=steps),indent=2)+'\n');print('STRICT',len(core),core,flush=True)
