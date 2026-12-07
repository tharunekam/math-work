"""Verify the actual Git tree of each relevant open or newly merged PR since the provider's snapshot."""
from pathlib import Path
from datetime import datetime,timezone
from hashlib import sha256
import json,importlib.util,os
p=Path(__file__).resolve().parent;src=p.parents[1]/'branch-census'
root=src/'recent-physical';os.chdir(root)
spec=importlib.util.spec_from_file_location('w840_delta',src/'physical-original.py')
delta=importlib.util.module_from_spec(spec);spec.loader.exec_module(delta)
scan=delta.import_scan(root/'physical_target.py');scan.OUT=p/'watermark-data';scan.OUT.mkdir(exist_ok=True)
meta=json.loads((p/'updated-prs.json').read_bytes());heads={str(row[0]):row[1] for row in meta['rows']}
result=delta.physical(scan,'lefttosolve2/open-math-agents',heads)
assert result['all_objects_verified']
out={'provider':json.loads((p/'production.json').read_bytes()),'watermark':meta['watermark'],'observed':meta['observed'],'complete':datetime.now(timezone.utc).isoformat(),'heads':heads,'physical':result}
(p/'watermark-result.json').write_text(json.dumps(out,indent=2)+'\n')
print('complete',len(heads),result['directories'],result['matches'],flush=True)
