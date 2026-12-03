"""Compile the pinned conditional helper and a separate root-qualified type/axiom guard under an externally held shared runtime lock."""
import datetime,hashlib,json,os,re,subprocess,time
from pathlib import Path
ev=Path(__file__).resolve().parent
root=ev.parent
ov=root/'helper-check-overlay'
runtime=root.parent/'lean-runtime'
fc=runtime/'formal-conjectures'
lean=runtime/'lean-4.33.1-linux/bin/lean';lake=lean.parent/'lake'
gethash=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
pins=json.loads((ev/'endpoint-compile-inputs.json').read_bytes())
manifest=json.loads((ev/'base-input-manifest.json').read_bytes())
assert pins['helper_source_sha256']==gethash(root/'P118Endpoint.lean')==gethash(ov/'P118Endpoint.lean')
assert pins['guard_sha256']==gethash(ov/'EndpointAudit.lean')
name=pins['inputs'][-1]['module']
assert gethash(ov/'OMAReductions'/(name+'.lean'))==manifest['files'][manifest['expected_prerequisite']]['sha256']
for entry in pins['inputs'][:-1]:
 for f,h in entry['compiled_dependency_hashes'].items():assert gethash(ov/'OMAReductions'/f)==h
env=os.environ.copy();env['PATH']=str(lean.parent)+':'+env['PATH']
path=subprocess.check_output([str(lake),'env','printenv','LEAN_PATH'],cwd=fc,env=env,text=True).strip()
env['LEAN_PATH']=os.pathsep.join([str(ov)]+[str((fc/p).resolve()) for p in path.split(os.pathsep) if p])
assert all(Path(v).is_absolute() for v in env['LEAN_PATH'].split(os.pathsep))
result={'started_at':now(),'scope':'conditional helper only','lean_version':subprocess.check_output([str(lean),'--version'],env=env,text=True).strip(),'helper_sha256':pins['helper_source_sha256'],'guard_sha256':pins['guard_sha256'],'stock_canonical_base':manifest['canonical_immutable_head'],'shared_lock':str(runtime/'runtime.lock'),'lean_path':env['LEAN_PATH'],'commands':[],'official_checker_run':False}
out=ev/'endpoint-kernel-receipt.json';result['status']='running';out.write_text(json.dumps(result,indent=2)+'\n')
jobs=[('canonical-reduction',['-o','OMAReductions/'+name+'.olean','OMAReductions/'+name+'.lean']),('conditional-helper',['-o','P118Endpoint.olean','P118Endpoint.lean']),('root-guard-and-axioms',['EndpointAudit.lean'])]
for tag,args in jobs:
 log=ev/('endpoint-'+tag+'.log');start=time.monotonic();s=now();result['active_stage']=tag;out.write_text(json.dumps(result,indent=2)+'\n'); print('starting',tag,s,flush=True)
 with log.open('wb') as output:
  try: code=subprocess.run([str(lean),*args],cwd=ov,env=env,stdout=output,stderr=subprocess.STDOUT,timeout=600).returncode
  except subprocess.TimeoutExpired:code=124
 entry={'stage':tag,'argv':[str(lean),*args],'cwd':str(ov),'started_at':s,'completed_at':now(),'seconds':round(time.monotonic()-start,3),'exit':code,'log':log.name,'log_sha256':gethash(log)}
 result['commands'].append(entry)
 if code!=0:result.update(status='failed',finished_at=now());out.write_text(json.dumps(result,indent=2)+'\n');print('failed',tag,code,flush=True);raise SystemExit(code)
 print('finished',tag,code,flush=True)
report=(ev/'endpoint-root-guard-and-axioms.log').read_text()
m=re.search(r"'Green14P118\.endpoint118' depends on axioms:\s*\[([^\]]*)\]",report)
assert m is not None,report
axioms=[x.strip() for x in m.group(1).split(',') if x.strip()];assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
assert gethash(ov/'P118Endpoint.lean')==pins['helper_source_sha256']==gethash(root/'P118Endpoint.lean')
result.update(status='kernel_checked_conditional_helper',finished_at=now(),guard_passed=True,actual_axioms=axioms,helper_olean_sha256=gethash(ov/'P118Endpoint.olean'),reduction_olean_sha256=gethash(ov/'OMAReductions'/(name+'.olean')));out.write_text(json.dumps(result,indent=2)+'\n');print(result['status'],axioms,flush=True)
