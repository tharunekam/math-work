#!/usr/bin/env python3
"""Read-only cross-binding of the actual E1191 fixed-width receipt and original ZIP.

No archived program, Lean process, frozen authenticator, network request, or Git
mutation is executed. Defaults address this preserved workspace packet. For a
relocated durable packet supply the explicit path arguments; use a new --output.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,re,stat,struct,zipfile
D=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--actual',type=Path,default=D/'actual/run-49279350710-1')
p.add_argument('--packet',type=Path,default=D/'packet')
p.add_argument('--reader',type=Path,default=D/'auth/authenticate.py')
p.add_argument('--reviews',type=Path,default=D/'review')
p.add_argument('--activation-readback',type=Path,default=D/'publication/activation-native-readback.json')
p.add_argument('--output',type=Path,default=D/'review/actual-result-peer-review.json')
args=p.parse_args();R=args.actual;P=args.packet;checks=[]
SESSION='sess-20261214-0607-026b';HEAD='f9916f8a4688391e99720d9ec7fd40a605ecc959';CLAIM='521460f935db30a6334e84364af75f96de42f757';LEAN='819816b2e0a3bf405af45ae5c7af2491d8f5bee6';RUN=49279350710;JOB=151617804736;ARTIFACT=16747358598
READER='c17bb0263f474d770ed38a54fe63b5c8a9a585735253877b88061864d7a2a07b';REPORT='b9d1d42a4d3512520b3e838efe94a41e3c9cc02b4db1a792c96797ce61cb37ca';ZIP_SHA='3ce793b66179bb0de44b3a8092f54c9531ab08c744d91e2c8af188cccf95d3a0';MANIFEST='02cee00212fc58ca60b3b6b0c40d2cdf253e37b2ccbf5e8d2a8dbbea0d181e75';SOURCE='6cd37df81488b7af270883e1882bdbbc316ea421c44d7ec0d298b4f8dbd99bd8';CONTRACT='ac562a439d3a3f5c49087a9655caab183be2646de0606188870b118b62a0c725'
def need(v,label):
 checks.append({'check':label,'passed':bool(v)})
 if not v:raise AssertionError(label)
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def js(p):return json.loads(p.read_bytes())
def same(b,r):f=fp(b);return all(f[k]==r[k] for k in ('bytes','sha256')) and ('git_blob' not in r or f['git_blob']==r['git_blob'])
need(not args.output.exists(),'fresh output preserves any prior review')
a=js(R/'authentication.json');invocation=js(R/'authentication-invocation.json');run=js(R/'run.json');jobs=js(R/'jobs.json');arts=js(R/'artifacts.json');job=jobs['jobs'][0];art=arts['artifacts'][0];pre=js(R/'reader-launch-precondition-1.json');activation=js(args.activation_readback)
need(fp((R/'authentication.json').read_bytes())['sha256']==REPORT,'exact genuine successful reader report')
need(a['status']=='AUTHENTICATED_COMPLETE_RESEARCH_GATE' and a['source_commit']==HEAD and a['session_id']==SESSION,'actual complete gate at exact activation')
need(fp(args.reader.read_bytes())['sha256']==a['authenticator_sha256']==invocation['reader_sha256_before']==invocation['reader_sha256_after']==READER,'executed independently reviewed reader unchanged before/after')
need(invocation['exit_code']==0 and invocation['elapsed_s']>0 and invocation['argv'][-1]=='--require-pass','actual single require-pass reader exit zero')
origin='/workspace/scratch/448e01ac7b0a/e1191-026b/fixed-width';expected_argv=['python3','-I',origin+'/auth/authenticate.py',origin+'/actual/run-49279350710-1',origin+'/actual/run-49279350710-1/authentication.json','--repo','/workspace/scratch/448e01ac7b0a/math-work','--commit',HEAD,'--run-id',str(RUN),'--attempt','1','--require-pass']
need(invocation['argv']==expected_argv,'exact preserved actual reader invocation')
for name,bound in invocation['outputs'].items():need(same((R/name).read_bytes(),bound),'actual reader output binding '+name)
stdout=js(R/'authentication.stdout');need((R/'authentication.stderr').read_bytes()==b'' and stdout['status']==a['status'] and stdout['sha256']==REPORT and stdout['error'] is None,'actual success stdout and empty stderr')
need(pre['status']=='READER_NOT_INVOKED' and pre['reader_executed'] is False and pre['lean_executed'] is False and pre['exception_type']=='FileNotFoundError','initial launch precondition failure preserved without a reader/native invocation')
need(fp(args.activation_readback.read_bytes())['sha256']=='c627d3c26172277dfe46b032629a5c151246f914f820ba91e44865c145f625a8' and activation['status']=='PASS','completed source-only activation readback exact receipt')
need(run['id']==job['run_id']==RUN and job['id']==JOB and run['head_sha']==job['head_sha']==HEAD,'actual API run/job/head identities')
need(run['status']==job['status']=='completed' and run['conclusion']==job['conclusion']=='success' and run['run_attempt']==job['run_attempt']==1,'actual completed successful attempt1')
need(run['path']=='.github/workflows/e1191-fixed-width-026b.yml' and run['repository']['full_name']=='tharunekam/math-work','exact workflow/repository')
need(jobs['total_count']==len(jobs['jobs'])==1 and all(x['status']=='completed' and x['conclusion']=='success' for x in job['steps']),'one successful complete native job')
need(arts['total_count']==len(arts['artifacts'])==1 and art['id']==ARTIFACT and art['workflow_run']['id']==RUN and art['workflow_run']['head_sha']==HEAD and art['expired'] is False,'unique actual original artifact provenance')
need(a['github_metadata']=={'run_id':RUN,'job_id':JOB,'artifact_id':ARTIFACT,'run_attempt':1,'run_conclusion':'success','job_conclusion':'success','artifact_name':'e1191-fixed-width-026b-49279350710-1'},'reader-bound complete hosted metadata')
for name,digest in a['external_evidence_hashes'].items():need(fp((R/name).read_bytes())['sha256']==digest,'actual reader-bound external input '+name)
raw=(R/'artifact.zip').read_bytes();need(len(raw)==art['size_in_bytes']==a['archive']['bytes']==3107662 and fp(raw)['sha256']==a['archive']['sha256']==ZIP_SHA and art['digest']=='sha256:'+ZIP_SHA,'full original ZIP API size/digest and reader binding')
with zipfile.ZipFile(R/'artifact.zip') as z:
 names=z.namelist();need(len(names)==len(set(names))==192 and z.testzip() is None,'all192 original ZIP members unique and CRC checked')
 data={name:z.read(name) for name in names};inventory=json.loads(data['artifact-manifest.json'])['files'];need({x['path'] for x in inventory}==set(names)-{'artifact-manifest.json'} and len(inventory)==191,'full artifact manifest closure')
 need(a['whole_zip_inventory']['members']==192 and a['whole_zip_inventory']['crc_verified'] is True and a['whole_zip_inventory']['payloads']==inventory,'actual frozen-reader inventory agrees with original bytes')
 for row in inventory:need(same(data[row['path']],row),'original member payload '+row['path'])
 m=json.loads(data['source-bindings.json']);sourceauth=json.loads(data['source-authentication.json']);results=json.loads(data['module-results.json']);commands=json.loads(data['commands.json']);modules=[x['module'] for x in m['sources']]
 need(fp(data['source-bindings.json'])['sha256']==MANIFEST and data['source-bindings.json']==(P/'source-bindings.json').read_bytes(),'frozen exact source manifest')
 need(modules==a['completed_modules'] and len(modules)==12 and len(commands)==40 and commands==a['authenticated_commands'],'complete12-module/40-command actual inventory')
 need(m['new_claim_commit']==sourceauth['ownership_claim_commit']==CLAIM and sourceauth['harness_commit']==HEAD and sourceauth['manifest_sha256']==MANIFEST,'actual source receipt exact original ownership and activation')
 for name,digest in a['control_hashes'].items():need(fp(data[name])['sha256']==digest and data[name]==(P/name).read_bytes(),'actual immutable control bytes '+name)
 need(data['prepared-workflow.yml']==(P/'prepared-workflow.yml').read_bytes() and fp(data['prepared-workflow.yml'])['sha256']=='6300969ad71e9e116ee082a840b8413da998fc8a79db75da3aae271c5ee18343','actual reviewed workflow bytes retained')
 accepted=json.loads(data['accepted-source-bindings.json']);need(m['sources'][:10]==accepted['sources'][:10] and {n:m['audit_names'][n] for n in modules[:10]}=={n:accepted['audit_names'][n] for n in modules[:10]},'first ten original accepted dependency rows/names unchanged')
 for row,bound in zip(m['sources'],a['committed_source_bindings']):
  source=data['sources/'+row['stage_path']];need(len(source)==row['candidate_bytes'] and fp(source)['sha256']==row['candidate_sha256'] and same(source,bound),'actual source/Git binding '+row['module'])
  need(bound['module']==row['module'] and bound['path']==row['candidate_path'],'exact candidate path '+row['module'])
 candidate=data['sources/lemmas/E1191Session026b/FixedWidthLowerMass.lean'];contract=data['sources/ExpectedTypesFixedWidth026b.lean']
 need(fp(candidate)['sha256']==SOURCE and fp(contract)['sha256']==CONTRACT,'actual new proof and independent contracts match source review')
 for name in ['low_annular_proxy_mass_from_upper_mean','low_annular_proxy_mass_fixed_width']:
  ct=re.search(r'^theorem '+name+r'\n(.*?) := by',candidate.decode(),re.M|re.S);et=re.search(r'^theorem '+name+r'_exact\n(.*?) :=',contract.decode(),re.M|re.S)
  need(ct is not None and et is not None and ct.group(1)==et.group(1),'actual public theorem and independent literal complete binder/conclusion '+name)
 need(results['status']=='ACCEPTED_RESEARCH' and results['successful_setup_and_proof_commands']==40 and results['source_authentication_sha256']==fp(data['source-authentication.json'])['sha256'] and results['runtime_pins_sha256']==fp(data['runtime-pins.json'])['sha256'],'complete native result/raw binding')
 for result in [a,sourceauth,results]:need(result['registered_H2_proved'] is False and result['root_proved'] is False and result['stock_verdict'] is None,'finite-scope flags never imply registered H2/root/stock')
 expected_commands=['runtime-download','runtime-extract','runtime-version','mathlib-cache']+[name.replace('.','_')+suffix for name in modules for suffix in ['-compile','-axioms','-kernel']]
 need([c['name'] for c in commands]==expected_commands and all(c['exit_code']==0 for c in commands),'actual40 ordered zero-exit setup/compiler/audit/kernel commands')
 logged=[]
 for line in (R/'job.log').read_text().splitlines():
  line=re.sub(r'^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z ?','',line)
  try:x=json.loads(line)
  except json.JSONDecodeError:continue
  if isinstance(x,dict) and 'name' in x and 'executed_argv' in x:logged.append(x)
 need(logged==commands,'every actual command dictionary matches original raw hosted job log')
 root='/home/runner/work/math-work/math-work';runtime='/home/runner/work/_temp/e1191-fixed-width-026b-runtime';resource_records={r['name']:r['resources'] for r in a['independent_resource_values']};maxrss=0
 for i,c in enumerate(commands):
  need(c['exit_code']==0 and 0<=c['seconds']<=c['timeout_seconds']+31,'bounded actual command '+c['name'])
  for suffix in ['stdout','stderr','resources']:need(fp(data[c['name']+'.'+suffix])['sha256']==c[suffix+'_sha256'],'actual raw '+suffix+' '+c['name'])
  need(c['executed_argv']==['/usr/bin/time','-v','-o',root+'/result/'+c['name']+'.resources','timeout','--kill-after=30s',str(c['timeout_seconds'])+'s',*c['argv']],'actual GNU time/timeout argv '+c['name'])
  resource=data[c['name']+'.resources'].decode();fields=resource_records[c['name']]
  need(all(k+': '+v in resource for k,v in fields.items()) and int(fields['Exit status'])==0 and int(fields['Maximum resident set size (kbytes)'])>0,'actual independent GNU resource fields '+c['name']);maxrss=max(maxrss,int(fields['Maximum resident set size (kbytes)'])*1024)
  if i>=4:
   module=modules[(i-4)//3];mode=(i-4)%3;path=module.replace('.','/')+'.lean';strict=['lean','-j1','-DElab.async=false','-DwarningAsError=true','--json'];argv=strict+['-o',path[:-5]+'.olean',path] if mode==0 else strict+['Audit_'+module.replace('.','_')+'.lean'] if mode==1 else ['leanchecker','-v',module]
   need(c['argv']==argv and c['cwd']==root+'/stage' and c['timeout_seconds']==(300 if mode==1 else 1200),'exact strict native compiler/audit/kernel argv '+c['name'])
   need(data[c['name']+'.stderr']==b'','native command empty actual stderr '+c['name'])
   if mode==2:need('replaying '+module in data[c['name']+'.stdout'].decode().splitlines(),'exact actual target kernel replay marker '+module)
 all_reports=[];allowed={'propext','Classical.choice','Quot.sound'}
 def reports(raw,targets,filename):
  messages=[json.loads(x) for x in raw.decode().splitlines() if x.strip()];need(len(messages)==len(targets),'all raw diagnostic counts '+filename);out=[]
  for target in targets:
   msg=next((x for x in messages if x.get('data','').startswith("'"+target['name']+"' ")),None);need(msg is not None and msg['severity']=='information' and msg['pos']=={'line':target['line'],'column':target['column']} and msg['fileName'].endswith(filename),'exact named information/position '+target['name'])
   text=' '.join(msg['data'].split());match=re.fullmatch("'"+re.escape(target['name'])+r"' depends on axioms: \[([^\]]*)\]",text)
   axioms=[x.strip() for x in match[1].split(',') if x.strip()] if match else []
   need(match is not None or text=="'"+target['name']+"' does not depend on any axioms",'recognized native axiom report '+target['name'])
   need(len(axioms)==len(set(axioms)) and set(axioms)<=allowed,'standard-only actual axiom set '+target['name']);out.append({**target,'axioms':axioms,'report':text})
  return out
 expected_objects=set()
 for row,result in zip(m['sources'],results['modules']):
  name=row['module'];slug=name.replace('.','_');need(result['module']==name and result['status']=='ACCEPTED_RESEARCH' and result['source_sha256']==row['candidate_sha256'] and result['warnings']==0 and all(result[x] for x in ['strict_warning_check','synchronous_elaboration','independent_kernel']),'actual accepted original module gates '+name)
  original=reports(data[slug+'-compile.stdout'],row['inventory']['original_prints'],row['stage_path']);targets=[{'name':n,'line':i+3,'column':0} for i,n in enumerate(m['audit_names'][name])];generated=reports(data[slug+'-axioms.stdout'],targets,'Audit_'+slug+'.lean');need(original==result['original_compile_axioms'] and generated==result['axioms'],'actual raw named reports agree with native module result '+name);all_reports+=original+generated
  need(data['audits/Audit_'+slug+'.lean']==('import '+name+'\n\n'+'\n'.join('#print axioms '+n for n in m['audit_names'][name])+'\n').encode(),'exact complete audit source '+name)
  base='objects/'+row['stage_path'][:-5]+'.olean';family={base}|({base+'.private',base+'.server'} if row['native_module_companions_expected'] else set());need({x['path'] for x in result['objects']}==family,'complete actual object family '+name);expected_objects|=family
  for obj in result['objects']:need(same(data[obj['path']],obj),'native result/object actual bytes '+obj['path'])
 need(len(all_reports)==122 and all_reports==a['independently_parsed_named_axioms'],'all104 generated plus18 original named reports independently re-parsed')
 need({x['name'] for x in all_reports if x['name'].startswith('ExpectedTypesFixedWidth026b.')}=={'ExpectedTypesFixedWidth026b.low_annular_proxy_mass_from_upper_mean_exact','ExpectedTypesFixedWidth026b.low_annular_proxy_mass_fixed_width_exact'},'both independent literal contracts audited')
 native={x['path']:x for x in a['actual_native_objects']};need(set(native)==expected_objects and len(native)==26 and all(x['completed_gate'] for x in native.values()),'all26 source-required native objects and companions accepted')
 for name,row in native.items():
  b=data[name];need(same(b,row) and len(b)>=96,'full actual native payload '+name);magic,version,flags,v,commit,address=struct.unpack('<5sBB33s40sQ',b[:88]);header={'magic':magic.decode(),'format':version,'flags':flags,'lean_version':v.rstrip(b'\0').decode(),'lean_commit':commit.decode(),'mapped_base':address}
  need(magic==b'olean' and version==2 and flags in {0,1} and v==b'4.33.1'.ljust(33,b'\0') and commit.decode()==LEAN and address>0 and address%8==0 and header==row['header'],'exact official serialized native header '+name)
 pins=json.loads(data['runtime-pins.json']);need(pins==a['runtime_pin_records'] and pins['formal_conjectures']=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and pins['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474' and pins['executable_sha256']==m['executable_sha256'] and pins['packages']==m['package_revisions'],'exact runtime/three executable/nine package pin records')
 need(data['runtime-version.stdout'].decode().strip()==pins['lean_version'] and LEAN in pins['lean_version'] and data['runtime-version.stderr']==b'' and data['lean-toolchain'].decode().strip()=='leanprover/lean4:v4.33.1','genuine compiler/toolchain output')
 need(json.loads(data['runtime-archive.json'])=={'bytes':m['lean_archive_bytes'],'sha256':m['lean_archive_sha256']} and fp(data['lake-manifest.json'])['sha256']==m['formal_manifest_sha256'],'full release and package manifest records preserved')
 extraction=json.loads(data['source-extraction.json']);need(extraction==a['original_source_extraction'] and extraction['exit_code']==0 and data['extraction/W96WeightInput.lean']==data['sources/W96WeightInput.lean'],'genuine original-source extraction result binds compiled bytes')
 for suffix in ['stdout','stderr','resources']:need(fp(data['extraction/regenerate.'+suffix])['sha256']==extraction[suffix+'_sha256'],'original extraction raw '+suffix)
 need('failure.json' not in names,'no native failure receipt in complete gate')
reviews={}
for name,expected in [('proof-source-review.json','ed64e8d1e8549a977af5273fd4fa1e7fb4a6eb21202ae1ff312e65f3b9f4f47c'),('gate-peer-review.json','4c72fbf99e7d4840cd465cda7092031db5e0ce01d9295587ed9f28b184584c15'),('artifact-reader-peer-review.json','40794513252bdef12ec1bacbde3dfe4ca0868bc1f5b669e624583c93ca62b228')]:
 b=(args.reviews/name).read_bytes();need(fp(b)['sha256']==expected,'exact independent prior review '+name);reviews[name]=fp(b)
report={'schema':'e1191-fixed-width-actual-result-peer-review-v1','session_id':SESSION,'reviewed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'ACTUAL_SOURCE_BOUND_E1191_FIXED_WIDTH_REVIEW_PASS','checks_passed':len(checks),'checks':checks,'blocking_findings':[],'parent_can_complete_exact_owned_scope':True,'claim_scope':'fixed_width_low_annular_lower_mass_026b','claim_commit':CLAIM,'activation':HEAD,'run_id':RUN,'job_id':JOB,'artifact_id':ARTIFACT,'actual_reader_report':fp((R/'authentication.json').read_bytes()),'reader_invocation':fp((R/'authentication-invocation.json').read_bytes()),'original_zip':fp(raw),'prior_reviews':reviews,'initial_reader_launch_precondition':fp((R/'reader-launch-precondition-1.json').read_bytes()),'activation_native_readback':fp(args.activation_readback.read_bytes()),'actual_dimensions':{'modules':12,'commands':40,'generated_axiom_reports':104,'original_axiom_reports':18,'total_named_axiom_reports':122,'literal_contracts':2,'native_objects_and_companions':26,'target_kernel_replays':12,'zip_members':192},'accepted_public_theorems':['E1191Session026b.FixedWidthLowerMass.low_annular_proxy_mass_from_upper_mean','E1191Session026b.FixedWidthLowerMass.low_annular_proxy_mass_fixed_width'],'maximum_recorded_rss_bytes':maxrss,'slowest_command':max(({'name':x['name'],'seconds':x['seconds']} for x in commands),key=lambda x:x['seconds']),'registered_H2_proved':False,'root_proved':False,'stock_verdict':None,'new_native_execution':False,'new_frozen_reader_execution':False,'artifact_redownloaded':False,'remote_mutations':False,'scope_released_by_this_review':False,'boundaries':['This review reread the original local ZIP bytes, all member payload identities/CRC, the two exact source/type files, raw named axiom JSON, source-required serialized object headers and actual replay markers.','The actual kernel evidence is the genuine hosted twelve-target leanchecker transcript. No Lean process or independent second kernel replay was run locally.','Runtime archive/executable identity records are authenticated; their large payloads are not included or re-executed locally.','Both finite helper theorems are complete under their exact original hypotheses. Registered H2/root, close-pair/isolation, stock acceptance, upstream publication and merge are outside this scope.','The preserved first reader-launch precondition failed before reader invocation. The frozen reader subsequently ran exactly once with --require-pass and exit0.'],'reproduction_inputs':{'actual':str(R),'packet':str(P),'reader':str(args.reader),'reviews':str(args.reviews),'activation_readback':str(args.activation_readback)},'review_source':fp(Path(__file__).read_bytes())}
args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'path':str(args.output),'checks_passed':len(checks),**fp(args.output.read_bytes())},indent=2))
