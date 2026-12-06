"""Audit a fixed recent Git-advertised pull-head range using the original W840 Git-object reader."""
from pathlib import Path
from datetime import datetime,timezone
import gzip,hashlib,importlib.util,json,os,sys
root=Path(__file__).resolve().parent
out=root/'recent-physical';out.mkdir(exist_ok=True);os.chdir(out)
spec=importlib.util.spec_from_file_location('w840_delta',root/'physical-original.py');delta=importlib.util.module_from_spec(spec);spec.loader.exec_module(delta)
step='Erdos687.erdos_687.parts.iii.R3.H1.R1.H1'; mass=step+'.R1.H1'
wanted=['proofs/'+step+'.lean','reductions/'+step+'.R2.lean','proofs/'+mass+'.lean','reductions/'+mass+'.R1.lean',*[f'proofs/{step}.R2.H{n}.lean' for n in range(1,5)]]
original=(root/'erdos601-upstream.py').read_bytes();old=b'TARGET="Erdos601.erdos_601"'
assert original.count(old)==1
adapted=original.replace(old,('TARGET="'+step+'"').encode());local=out/'physical_target.py';local.write_bytes(adapted)
(out/'finite-current-targets.json').write_text(json.dumps({'prime_gap':{'exact':wanted,'alternatives':step}},indent=2)+'\n')
scan=delta.import_scan(local)
scan.OUT=out
ids=json.loads(gzip.decompress((root/'pull-refs.json.gz').read_bytes()))
numbers=sorted(ids,key=int,reverse=True)
start,stop=map(int,sys.argv[1:3]);limit=min(stop,len(numbers))
assert 0<=start<limit
for lower in range(start,limit,128):
 selected={n:ids[n] for n in numbers[lower:min(lower+128,limit)]}
 path=out/(str(lower)+'-'+str(lower+len(selected))+'.json')
 if path.exists():
  state=json.loads(path.read_bytes());assert state['heads']==selected and state['result']['all_objects_verified'];continue
 when=datetime.now(timezone.utc).isoformat()
 result=delta.physical(scan,'lefttosolve2/open-math-agents',selected)
 final={'started':when,'finished':datetime.now(timezone.utc).isoformat(),'public_advertisement_sha256':'abb71ebca97d2ebd42484a2da1a29c6ee03b623e59f9db97dae0d8e67ea140a3','original_reader_commit':'707fa54bc0d225aa7966e323fc8e234b0e29d3ba','original_reader_sha256':hashlib.sha256(original).hexdigest(),'adapted_reader_sha256':hashlib.sha256(adapted).hexdigest(),'targets':wanted,'heads':selected,'result':result}
 path.write_text(json.dumps(final,separators=(',',':'))+'\n');print('RECENT',lower,len(selected),result['root_count'],result['directories'],len(result['matches']),flush=True)
