#!/usr/bin/env python3
"""Independent authentication of E107's stock successes and native staging failure."""
from pathlib import Path, PurePosixPath
import ast, datetime, difflib, gzip, hashlib, json, re, stat, zipfile

ROOT=Path('/workspace/scratch/68e06c5b6da3')
P=ROOT/'math-work/verification/e107-reduced-9538/session-n2xr/canonical-interface/stock-native-run-48927655229'
OUT=Path(__file__).resolve().parent
RUN=48927655229; JOB=150481961683; ATTEMPT=1
WORKER='ace555e7ad78ce0b9d2025b13e1110d0c7f396b2'
SESSION='sess-20261211-2304-n2xr'
ALLOW={'propext','Classical.choice','Quot.sound'}
EXPECTED_ZIP='3e98b37166b371de8380825ceb31674f661a4fe6687e51e6955b609381253888'
FLAGS=['--root=.','-j1','-M24000','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','--json']
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def js(p):return json.loads(p.read_bytes())
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def pin(r):return {k:r[k] for k in ['bytes','sha256','git_blob']}

tracked=[P/'artifact.zip',P/'authentication.json',P/'auth/AUTHENTICATOR_INDEX.json']
tracked += sorted((P/'metadata').glob('*'))
before={str(f.relative_to(P)):sha(f) for f in tracked if f.is_file()}
index=js(P/'auth/AUTHENTICATOR_INDEX.json')
assert len(index['files'])==19
for row in index['files']:assert fp((P/row['path']).read_bytes())==pin(row),row['path']
baseline=(P/'auth-baseline/audit_artifact.py').read_bytes()
adapted=(P/'auth/audit_artifact.py').read_bytes()
assert fp(baseline)['git_blob']=='edebb955b1d5db1bce87f2d4dbd13a6070af2d86'
assert fp(adapted)['git_blob']=='4f4e23bcb2f7df863a4010e9e5011daef746d55d'
ind=js(OUT/'immutable-readbacks.json')
assert not ind['baseline']['isError']
assert ind['baseline']['result']['content'].encode()==baseline
local_names={'driver':'source-check.py','request':'source-request.json','workflow':'source-workflow.yml'}
immutable={}
for row in ind['readbacks']:
 assert not row['isError'] and row['ref']==WORKER
 raw=row['result']['content'].encode()
 assert fp(raw)['git_blob']==row['result']['sha']
 assert raw==(P/'auth'/local_names[row['key']]).read_bytes()
 immutable[row['key']]=fp(raw)
checkpoint=js(OUT/'authenticator-checkpoint-readbacks.json')
checkpoint_rows={r['key']:r for r in checkpoint};assert all(not r['isError'] for r in checkpoint_rows.values())
cp=json.loads(checkpoint_rows['auth_commit']['result']['content'])
assert cp['sha']=='cb0cef6337d68bbc223aa30b55fc5a41e87921fe'
assert checkpoint_rows['frozen_authenticator']['result']['sha']==fp(adapted)['git_blob']
assert checkpoint_rows['frozen_authenticator']['result']['content'].encode()==adapted
substitutions=js(P/'auth/substitutions.json')
if isinstance(substitutions,dict):substitutions=substitutions['substitutions']
patched=baseline.decode()
for old,new,count in substitutions:
 assert patched.count(old)==count
 patched=patched.replace(old,new)
assert patched.encode()==adapted
reversed_text=adapted.decode()
for old,new,count in reversed(substitutions):
 assert reversed_text.count(new)==count
 reversed_text=reversed_text.replace(new,old)
assert reversed_text.encode()==baseline
assert ast.dump(ast.parse(reversed_text),include_attributes=False)==ast.dump(ast.parse(baseline),include_attributes=False)
def needs(tree):return sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='need' for n in ast.walk(tree))
assert needs(ast.parse(baseline))==needs(ast.parse(adapted))==95
functions=[{n.name:ast.dump(n,include_attributes=False) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef) and n.name!='main'} for s in [baseline,adapted]]
assert functions[0]==functions[1] and len(functions[0])==6
request=js(P/'auth/source-request.json')
gated=js(ROOT/'e64-publication-review/continued-session/e107-gate-review/independent-gate-review.json')
assert immutable['driver']==gated['candidate_files']['check.py']
assert immutable['request']==gated['candidate_files']['request.json']
assert immutable['workflow']==gated['candidate_files']['e107-canonical-n2xr.yml']
assert request['execution']['strict_compiler_flags']==FLAGS
run=js(P/'metadata/run-final.json');jobs=js(P/'metadata/jobs-final.json');artifact=js(P/'metadata/artifact.json')
assert run['id']==RUN and run['head_sha']==WORKER and run['run_attempt']==ATTEMPT and run['workflow_id']==450683867
assert run['event']=='push' and run['repository']['full_name']=='tharunekam/math-work'
assert run['head_branch']=='swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2'
assert run['status']=='completed' and run['conclusion']=='failure'
assert len(jobs['jobs'])==1;job=jobs['jobs'][0]
assert job['id']==JOB and job['run_id']==RUN and job['status']=='completed' and job['conclusion']=='failure'
assert job['name']=='canonical-stock-and-native'
assert artifact['id']==16596697453 and artifact['name']==f'e107-canonical-n2xr-{RUN}-{ATTEMPT}' and not artifact['expired']
assert artifact['workflow_run']['id']==RUN and artifact['workflow_run']['head_sha']==WORKER
assert artifact['workflow_run']['head_branch']==run['head_branch']
assert (P/'artifact.zip').stat().st_size==artifact['size_in_bytes']==25797287
assert sha(P/'artifact.zip')==EXPECTED_ZIP and artifact['digest']=='sha256:'+EXPECTED_ZIP
assert cp['committer']['date'] < artifact['created_at']
static={'schema':'e107-independent-authenticator-adaptation-v1','session_id':SESSION,'status':'PASS_EXACT_FROZEN_ADAPTER_REVIEW',
 'baseline':fp(baseline),'adapted':fp(adapted),'mapping_count':len(substitutions),'replacement_count':sum(x[2] for x in substitutions),
 'exact_reverse_bytes':True,'complete_AST_equal_after_reversal':True,'unchanged_helper_names':list(functions[0]),'need_calls':95,
 'all_19_indexed_files_verified':True,'immutable_worker_inputs':immutable,'frozen_authenticator_commit':cp['sha'],'frozen_authenticator_commit_utc':cp['committer']['date'],
 'artifact_created_utc':artifact['created_at'],'frozen_before_artifact_creation':True,
 'acceptance_policy_unchanged':True,'limits':['The original auditor authenticates incomplete archives without claiming acceptance. Its early incomplete-result return does not independently validate every completed stock stage; this separate terminal review does.','The same-kernel leanchecker replay is not an independently implemented kernel.']}
save(OUT/'static-adapter-review.json',static)

with zipfile.ZipFile(P/'artifact.zip') as z:
 infos=z.infolist();assert len(infos)==201 and len({i.filename for i in infos})==201
 assert sum(i.file_size for i in infos)==58044088
 assert all(not i.is_dir() for i in infos)
 all_fps={}
 for i in infos:
  path=PurePosixPath(i.filename)
  assert not path.is_absolute() and '..' not in path.parts and '\\' not in i.filename and path.as_posix()==i.filename
  assert stat.S_IFMT(i.external_attr>>16) in [0,stat.S_IFREG] and not(i.flag_bits&1)
  h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(i.file_size).encode()+b'\0')
  with z.open(i) as f:
   for block in iter(lambda:f.read(1024*1024),b''):h.update(block);g.update(block)
  all_fps[i.filename]={'bytes':i.file_size,'sha256':h.hexdigest(),'git_blob':g.hexdigest()}
 assert z.testzip() is None
 summary_names=[n for n in all_fps if n.endswith('/result/summary.json')]
 assert summary_names==['_temp/result/summary.json'];prefix='_temp/result/'
 result_fps={n[len(prefix):]:f for n,f in all_fps.items() if n.startswith(prefix)}
 def raw(n):
  assert PurePosixPath(n).as_posix()==n and '..' not in PurePosixPath(n).parts
  assert result_fps[n]['bytes']<=16*1024*1024
  return z.read(prefix+n)
 def data(n):return json.loads(raw(n))
 sums={}
 for line in raw('SHA256SUMS').decode().splitlines():
  m=re.fullmatch(r'([0-9a-f]{64})  (.+)',line);assert m and m[2] not in sums;sums[m[2]]=m[1]
 assert len(sums)==172 and set(sums)==set(result_fps)-{'SHA256SUMS'}
 assert all(result_fps[n]['sha256']==h for n,h in sums.items())
 inventory=[{'path':n,**f} for n,f in sorted(all_fps.items())]
 (OUT/'all-member-identities.json.gz').write_bytes(gzip.compress((json.dumps(inventory,sort_keys=True)+'\n').encode(),mtime=0))
 s=data('summary.json')
 assert s['schema']=='e107-canonical-stock-native-receipt-v1' and s['github_sha']==s['driver_checkout_commit']==WORKER
 assert str(s['github_run_id'])==str(RUN) and str(s['github_run_attempt'])=='1'
 assert s['session']==SESSION and s['scope']==request['scope'] and s['execution_policy']==request['execution']
 assert s['complete'] is False and s['stock_sequence_accepted'] is True and s['strict_native_sequence_accepted'] is False
 assert all(s[k] is False for k in ['root_problem_proved','all_990_canonical_leaves_proved','publication_performed'])
 assert s['candidate_sources']==request['stages']
 for field,member,local in [('driver_sha256','provenance/check.py','source-check.py'),('request_sha256','provenance/request.json','source-request.json'),('workflow_sha256','provenance/e107-canonical-n2xr.yml','source-workflow.yml')]:
  assert raw(member)==(P/'auth'/local).read_bytes() and result_fps[member]['sha256']==s[field]
 assert raw('setup/workflow.yml')==(P/'auth/source-workflow.yml').read_bytes()
 extra_prefix='math-work/math-work/driver/verification/e107-reduced-9538/session-n2xr/canonical-interface/gate/'
 for local,remote in [('source-check.py','check.py'),('source-request.json','request.json'),('source-workflow.yml','e107-canonical-n2xr.yml')]:
  assert z.read(extra_prefix+remote)==(P/'auth'/local).read_bytes()
 expected_inputs=request['upstream']['trusted_files']+request['canonical'];assert len(expected_inputs)==104
 assert set(s['inputs_before'])=={r['path'] for r in expected_inputs}
 for row in expected_inputs:
  f=result_fps['inputs/upstream/'+row['path']]
  assert f==s['inputs_before'][row['path']]
  assert f['bytes']==row['bytes'] and f['git_blob']==row['git_blob'] and ('sha256' not in row or f['sha256']==row['sha256'])
 for row in request['stages']:
  assert result_fps['inputs/candidates/'+row['path']]==pin(row)
 runtime=data('runtime.json');assert runtime==s['runtime']
 for k in ['compiler_sha256','lake_sha256','leanchecker_sha256','lake_manifest_sha256','mathlib_commit']:
  assert runtime[k]==request['runtime'][k]
 assert runtime['formal_commit']==request['runtime']['commit'] and request['runtime']['lean_commit'] in runtime['version']
 lock=data('runtime-before/lake-manifest.json')
 assert result_fps['runtime-before/lake-manifest.json']['sha256']==runtime['lake_manifest_sha256']
 assert runtime['packages']==[{'name':p['name'],'rev':p['rev']} for p in lock['packages']]
 assert raw('runtime-before/lean-toolchain').decode().strip()=='leanprover/lean4:v4.33.1'
 assert raw('runtime-before/lakefile.toml')==(P/'auth/formal-lakefile.toml').read_bytes()
 assert data('inputs/upstream/data/catalog.json')['meta']['upstreamCommit']==runtime['formal_commit']
 cwd='/home/runner/work/math-work/math-work/upstream';formal='/home/runner/work/math-work/math-work/formal'
 result='/home/runner/work/_temp/result';build=result+'/native/build';sdk='/home/runner/work/_temp/lean-4.33.1-linux'
 assert s['stock_environment']=={'OMA_FC':formal,'OMA_NO_LOCAL_CHECKS':None}
 paths=s['native_search_roots'];assert paths[0]==build and paths[-1]==sdk+'/lib/lean'
 allowed_paths={formal+'/.lake/build/lib/lean',sdk+'/lib/lean'}|{formal+'/.lake/packages/'+x['name']+'/.lake/build/lib/lean' for x in lock['packages']}
 assert all(p in allowed_paths for p in paths[1:])
 assert set(s['stock'])=={'root','child','leaf'} and len(s['commands'])==4
 commands={c['label']:c for c in s['commands']};assert len(commands)==4
 job_log=(P/'metadata/job.log').read_text()
 def command(c,label,argv,directory,timeout,exitcode):
  assert c==commands[label]==data('raw/'+label+'.json')
  assert c['label']==label and c['argv']==argv and c['cwd']==directory
  assert c['completed'] is True and c['exit_code']==exitcode and c['seconds']>0
  assert c['timeout_seconds']==timeout and c['kill_grace_seconds']==30
  assert c['executed_argv']==['/usr/bin/time','-v','-o',result+'/raw/'+label+'.resources','timeout','--kill-after=30s',str(timeout)+'s',*argv]
  for suffix in ['stdout','stderr','resources']:
   path='raw/'+label+'.'+suffix
   assert c[suffix]==path and c[suffix+'_sha256']==result_fps[path]['sha256']
  assert re.search(r'(?m)^\s*Exit status: '+str(exitcode)+r'\s*$',raw(c['resources']).decode())
  assert re.search(r'(?m)^\S+ '+re.escape(label)+' '+str(exitcode)+' '+re.escape(str(c['seconds']))+r'\s*$',job_log)
 def object_set(stem):
  names=[n for n in result_fps if n.startswith(stem+'.olean') and PurePosixPath(n).parent==PurePosixPath(stem).parent]
  assert stem+'.olean' in names
  with z.open(prefix+stem+'.olean') as f:assert f.read(5)==b'olean'
  return {PurePosixPath(n).name:result_fps[n] for n in names}
 stages=[]
 for i,row in enumerate(request['stages']):
  state=s['stock'][row['id']];label='stock-'+row['id'];vr='stock/'+row['id']+'/verdict.json'
  command(state['command'],label,['bash','tools/check.sh',row['path'],result+'/'+vr],cwd,3600,0)
  v=data(vr);assert v==state['verdict'] and result_fps[vr]['sha256']==state['verdict_sha256']
  assert state['accepted'] is True and v['ok'] is True and v['errors']==[] and v['file']==row['path']
  assert all(v.get(k)==val for k,val in row['expected'].items())
  assert len(v.get('hypotheses',[]))==row['hypothesis_count']
  log=v['log'];assert log.count('OMA guard: ok')==1 and 'sorryAx' not in log
  nonce=re.findall(r'(?m)^OMA_AUDIT_[0-9a-f]{32}$',log);assert len(nonce)==1
  ax=re.findall(r"'"+re.escape(row['expected']['theorem'])+r"'\s+depends on axioms:\s*\[([^\]]*)\]",log)
  assert len(ax)==1 and log.index("'"+row['expected']['theorem']+"'")>log.index(nonce[0])
  used=[a.strip() for a in ax[0].split(',') if a.strip()];assert used==state['axioms'] and set(used)<=ALLOW
  closure=request['canonical']+request['stages'][:i];assert set(state['modules'])=={r['module'] for r in closure}
  for dep in closure:
   rec=state['modules'][dep['module']];stem='stock-modules/'+dep['module'].replace('.','/')
   assert result_fps[stem+'.lean']==rec['source']==pin(dep)
   assert object_set(stem)==rec['objects']
   assert (stem+'.trace' in result_fps)==('lake_trace' in rec)
   if 'lake_trace' in rec:assert result_fps[stem+'.trace']==rec['lake_trace']
  (OUT/('stock-'+row['id']+'-verdict.json')).write_bytes(raw(vr))
  stages.append({'id':row['id'],'source':pin(row),'path':row['path'],'verdict':v,'verdict_identity':result_fps[vr],
   'command':state['command'],'axioms':used,'nonce':nonce[0],'canonical_module_count':len(closure)})
 root=request['stages'][0];module=root['module'];label='native-'+module+'-compiler'
 assert [c['label'] for c in s['commands']]==['stock-root','stock-child','stock-leaf',label]
 assert set(s['native'])=={module};native=s['native'][module]
 assert native['complete'] is False and 'kernel' not in native
 stem='native/build/'+module.replace('.','/')
 assert result_fps[stem+'.lean']==native['source']==pin(root)
 argv=[sdk+'/bin/lean',*FLAGS,'-o',module.replace('.','/')+'.olean',module.replace('.','/')+'.lean']
 command(native['compiler'],label,argv,build,1800,1)
 assert native['compiler']['seconds']==0.091
 assert raw('raw/'+label+'.stderr')==b''
 diagnostics=[json.loads(line) for line in raw('raw/'+label+'.stdout').decode().splitlines() if line.strip()]
 assert len(diagnostics)==1;diag=diagnostics[0]
 assert diag['severity']=='error' and diag['pos']=={'column':0,'line':1}
 assert diag['fileName']==module.replace('.','/')+'.lean'
 ancestor=root['imports'][0];missing=build+'/'+ancestor.replace('.','/')+'.olean'
 assert diag['data']==f"object file '{missing}' of module {ancestor} does not exist"
 assert 'native/build/'+ancestor.replace('.','/')+'.olean' not in result_fps
 ancestor_stem='stock-modules/'+ancestor.replace('.','/')
 genuine=object_set(ancestor_stem)
 assert native['imports']=={ancestor:{'path':formal+'/.lake/build/lib/lean/'+ancestor.replace('.','/')+'.olean','objects':genuine}}
 assert stem+'.olean' not in result_fps
 assert s['failure']=='Strict native compiler failed: '+module
 assert 'generated_audit' not in s
 (OUT/'failed-native-command.json').write_bytes(raw('raw/'+label+'.json'))
 (OUT/'failed-native.stdout').write_bytes(raw('raw/'+label+'.stdout'))
 save(OUT/'failed-native-diagnostics.json',diagnostics)
 report={'schema':'e107-independent-terminal-partial-stock-review-v1','session_id':SESSION,'reviewer':'/root/submission_review',
  'reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHENTICATED_THREE_STOCK_ACCEPTANCES_NATIVE_IMPORT_STAGING_FAILURE',
  'run':RUN,'job':JOB,'attempt':ATTEMPT,'worker':WORKER,'run_conclusion':run['conclusion'],'job_conclusion':job['conclusion'],
  'artifact_id':artifact['id'],'artifact_bytes':25797287,'artifact_sha256':EXPECTED_ZIP,'all_zip_member_count':201,
  'expanded_bytes':58044088,'all_201_member_hashes_and_CRC_verified':True,'checksummed_result_files':172,
  'extra_28_driver_evidence_members_hashed':True,'immutable_harness_source_pins':immutable,'all_104_trusted_source_pins_verified':True,
  'canonical_base':request['upstream']['commit'],'canonical_tools_tree':request['upstream']['tools_tree'],'runtime':runtime,
  'stock_sequence_independently_authenticated':True,'stock_stages':stages,'strict_native_sequence_accepted':False,'complete':False,
  'strict_native_compiler_passes':0,'strict_native_compiler_failures':1,'native_kernel_replays_executed':0,
  'generated_type_and_seven_axiom_audit_executed':False,'failed_native_command':native['compiler'],'exact_error':diag,
  'missing_build_object':missing,'genuine_stock_ancestor':{'module':ancestor,'path':native['imports'][ancestor]['path'],'objects':genuine},
  'diagnostic_inference':'The exact source import was resolved under the newly created native/build/OMAReductions prefix, while the authenticated required object existed under the Formal Conjectures stock object root. This is a concrete import-prefix staging mismatch, not an observed mathematical counterexample or resource exhaustion.',
  'stock_hypotheses_caveat':'Preserved verbatim: the raw child verdict text for H2 includes the following scoped set_option lines because of the stock textual metadata extractor. The source bytes and accepted guard are unchanged; the separate strict generated exact-type audit was not reached.',
  'full_990_canonical_leaves_proved':False,'full_erdos107_proved':False,'publication_performed':False,'new_lean_execution':False,
  'job_log_sha256':sha(P/'metadata/job.log'),
  'limits':['This authenticates completed stock stages separately from the failed full requested gate. No complete native or full-problem acceptance is claimed.',
   'The unchanged stock checker retains only the last6000 inner Lean-log characters. This review preserves raw verdicts and complete outer streams and does not invent missing raw diagnostic source positions.',
   'Final native/post-run invariance and generated contract/axiom audit gates were not reached. Their absence is retained rather than treated as passing.',
   'No run polling, artifact download, Lean rerun, peer-file mutation, remote mutation or gate weakening was performed by this reviewer.']}
 save(OUT/'independent-terminal-review.json',report)
after={str(f.relative_to(P)):sha(f) for f in tracked if f.is_file()}
assert before==after,'Frozen peer input changed during review'
save(OUT/'peer-input-preservation.json',{'before':before,'after':after,'all_equal':True})
print(json.dumps({'status':report['status'],'stock_stage_count':3,'stock_exit_codes':[x['command']['exit_code'] for x in stages],
 'stock_seconds':[x['command']['seconds'] for x in stages],'native_exit':1,'native_seconds':0.091,'complete':False,'all_members':201,'result_files':172},indent=2))
