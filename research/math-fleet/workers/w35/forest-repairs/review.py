from pathlib import Path
import hashlib,importlib.util,json,re,yaml,copy,ast
D=Path(__file__).resolve().parent
def load(n,f):
 s=importlib.util.spec_from_file_location(n,f);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
J=lambda p:json.loads(p.read_bytes())
S=lambda b:hashlib.sha256(b).hexdigest()
R=load('rp',D/'run.py');H=load('hv',D.parent/'helper_verify.py');T=load('tm',D/'telemetry.py')
m=J(D/'manifest.json');spec=J(D/'specs.json');sigs=J(D/'signatures.json')
assert R.SPECS_SHA256==S((D/'specs.json').read_bytes()) and R.SIGNATURES_SHA256==S((D/'signatures.json').read_bytes())
wf=yaml.safe_load((D/'workflow.yml').read_text()); assert wf['permissions']=={'contents':'read'}
trigger=wf.get('on',wf.get(True));assert trigger['push']['paths'][0]==R.WORKFLOW
job=next(iter(wf['jobs'].values()));assert job['if']=="github.repository == 'tharunekam/math-work' && github.ref == 'refs/heads/research/math-fleet/w35'"
report={};markers=set();controls=[]
for name,x in zip(['ForestScalarV2','ForestTailV2','ForestBridgeV2'],m['stages']):
 pr=R.make_profile(H,T,name,sigs,spec)
 assert pr['validate'](m)==[x]
 src=(D/'sources'/(name+'.lean')).read_text(); assert pr['inspect'](src,x)==(R.MODULE,x['declarations'])
 output,audit=pr['stage'](src,x);lines=output.splitlines()
 assert [a['theorem'] for a in audit]==x['declarations']
 for a in audit:
  assert lines[a['marker_line']-1]=='#print "'+a['nonce']+'"' and lines[a['report_line']-1]=='#print axioms _root_.'+a['theorem']
  assert a['nonce'] not in markers;markers.add(a['nonce'])
 for g in x['public_guard_names']:assert 'example : '+sigs[g]+' :=\n  @_root_.'+g+'\n' in output
 assert any(s.get('run','').rstrip().endswith('--stage '+name) for s in job['steps'])
 report[name]=dict(sha256=x['sha256'],bytes=x['bytes'],audits=len(audit),exact_guards=len(x['public_guard_names']))
 for lab,func in [('source_tamper',lambda:pr['inspect'](src+' ',x)),('changed_control',lambda:pr['validate']({**m,'control_gate':{**m['control_gate'],'status':'UNVERIFIED'}})),('changed_audit_inventory',lambda:pr['validate']({**m,'stages':[]}))]:
  try:func()
  except (ValueError,RuntimeError,AssertionError) as e:controls.append([name,lab])
  else:raise AssertionError(lab)
out=dict(status='STATIC_PREPARATION_PASSED',stages=report,checks=dict(fully_positioned_unique_nonce_audits=len(markers),malformed_controls_rejected=len(controls),source_hash_and_full_guard_coverage=True,workflow_uses_correct_path=True,canonical_warmup_readonly=True),negative_controls=controls,control=m['control_gate'],file_sha256={n:S((D/n).read_bytes()) for n in ['run.py','workflow.yml','manifest.json','specs.json','signatures.json','telemetry.py','origin.json']},official_checked=False,target_complete=False)
(D/'review.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out['stages']));print(out['file_sha256'])
