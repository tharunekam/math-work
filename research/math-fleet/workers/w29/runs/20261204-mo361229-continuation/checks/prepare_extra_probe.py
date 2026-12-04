"""Generate a canonical-import probe independent of the Euler probe's new declarations."""
from pathlib import Path
import hashlib,json,re,sys
r=Path(__file__).resolve().parent
name=sys.argv[1]; assert re.fullmatch('[a-z][a-z0-9-]+',name)
d=r/'work'/name; config=json.loads((d/'probe-spec.json').read_text())
prefix=(r/'verification/probe.lean').read_text().split('namespace ProfiniteDomain.ArithmeticInvariants\n')[0]
assert '#print axioms' not in prefix
chunks=[prefix]
for f in config['modules']:
 s=(d/f).read_text()
 keep='\n'.join(l for l in s.splitlines() if not re.match(r'^(module$|(?:public )?import |@\[expose\] public section$|#print axioms )',l))
 chunks.append(keep+'\n')
for n in config['theorems']:chunks.append('#print axioms '+n+'\n')
source='\n'.join(chunks);assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom)\b',source)
(d/'probe.lean').write_text(source)
req=json.loads((r/'verification/probe_request.json').read_text());req.update(source_sha256=hashlib.sha256(source.encode()).hexdigest(),purpose=config['purpose'],requested_helper_axiom_reports=config['theorems']);(d/'probe_request.json').write_text(json.dumps(req,indent=2)+'\n')
w=(r/'verification/workflow.yml').read_text().replace('W29 research Lean probe','W29 '+name+' research check').replace('w29-research-probe','w29-'+name+'-probe').replace('/w29/verification','/w29/verification-'+name).replace('w29-lean-probe.yml','w29-'+name+'.yml');(d/'workflow.yml').write_text(w)
print(name,len(source.encode()),req['source_sha256'])
