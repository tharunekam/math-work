import pathlib,json,hashlib,zipfile,re,datetime
base=pathlib.Path('/home/agent/.codex/skills/remote-skills/.math-runtime-sess-20261214-0603-a4gm/artifact-row726-49261198345')
p=base/'extracted'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(n):return json.loads((p/n).read_text())
def checkfile(meta,path=None):
 b=(p/(path or meta['path'])).read_bytes()
 assert len(b)==meta['bytes'],str(path or meta)
 assert sha(b)==meta['sha256'],str(path or meta)
 if 'git_blob'in meta:assert blob(b)==meta['git_blob'],str(path or meta)
 return b
zbytes=(base/'row726-run-49261198345.zip').read_bytes()
assert len(zbytes)==3636611 and sha(zbytes)=='b6e07f15d86f40d4ddccd709cfc13f3e4e5df56a33b9f685396051ef17a7fdbd'
with zipfile.ZipFile(base/'row726-run-49261198345.zip') as z:
 names=z.namelist()
 assert len(names)==197 and len(set(names))==197 and all(not n.startswith('/') and '..' not in pathlib.PurePosixPath(n).parts for n in names)
 assert sum(len(z.read(n)) for n in names)==12321942
 for n in names: assert z.read(n)==(p/n).read_bytes(),n
e=read('evidence-index.json');assert len(e)==195
assert set(x['path']for x in e)==set(names)-{'evidence-index.json','critical-export-index.json'}
for x in e:checkfile(x)
r=read('receipt.json');c=read('commands.json');m=read('harness/manifest.json');launch=read('harness/launch.json')
assert m['source_provenance']=={'checkpoint':'9ca23ca3d1727737c81a06f39f27e8fea1d185b9','claim_commit':'1c7d5320e58b28e03e4db80deb68a2ffb5b50080','scope':'h3_row726_ordinary16693_compact_9a73','session_id':'sess-20261214-0600-9a73'}
assert m['claim_commit']=='bf275fa7849e1b99ca7ad9ace4e0ca64684c6232'
assert sha((p/'receipt.json').read_bytes())=='73118619e30a79b8eb01df66799523efdd9c8a5725b457f9a902ee64c5a44878'
assert r['success'] is True and r['status']=='ROW726_ACCEPTED' and r['original_row_726_proved'] is True
assert r['whole_H3_proved'] is False and r['stock_verdict'] is None
assert r['control_head']=='4ccdf3aaccb4a6605ca77fc5b7453e5e15d2e9fe'
assert r['workflow']['GITHUB_RUN_ID']=='49261198345' and r['workflow']['GITHUB_RUN_ATTEMPT']=='1'
assert r['session_id']=='sess-20261214-0603-a4gm' and r['scope']=='h3_row726_ordinary16693_compact_9a73'
policy=dict(command_timeout_seconds=300,host_headroom_mib=512,job_budget_seconds=2700,lean_heap_mib=3500,lean_num_threads=1,output_mib=32,rss_limit_mib=3500,rss_poll_seconds=0.05)
assert r['resource_policy']==policy==m['resource_policy']
assert len(c)==26==r['command_count']
assert r['toolchain']['toolchain']=='leanprover/lean4:v4.33.1' and r['toolchain']['compiler_commit']=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
assert r['toolchain']['mathlib_loaded'] is False
assert r['toolchain']['archive_sha256']=='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
assert r['toolchain']['binary_sha256']=={'lean':'e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550','leanchecker':'84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0'}
assert r['runner_sha256']=='cd8ee94888da2026935df7a5b1e8fcf736083dfdbcd761ac6afda977e0964ead'
assert r['manifest_sha256']=='5dcb85cc803351e7c0624d8954cb66cecaf1a9d9a695cc1b6bda39b647898523'
for n,h in launch['pins'].items():assert sha((p/'harness'/n).read_bytes())==h,n
s=read('source-manifest.json');sources=s['sources'];assert len(sources)==12 and s['selected_source_bytes']==404535
assert sum(x['bytes']for x in sources)==404535
native=read('native-manifest.json');assert len(native)==24 and len({x['path']for x in native})==24
for x in native:checkfile(x,'native/'+x['path'])
assert set(x['path']for x in native)=={x['stage_path']for x in sources}|{x['stage_path'][:-5]+'.olean'for x in sources}
for i,x in enumerate(c):
 assert x['index']==i and x['exit_code']==0 and x['status']=='passed' and x['resource_policy']==policy
 assert x['timeout_seconds']==300 and x['elapsed_seconds']<300
 assert x['timed_out'] is False and x['memory_limit_hit'] is False and x['output_limit_hit'] is False
 assert x['sampled_group_peak_rss_bytes']<=3500*1024**2
 for k in ['stdout','stderr','resources']:checkfile(x[k])
 samples=[json.loads(y)for y in (p/x['resources']['path']).read_text().splitlines()]
 assert max(y['rss_bytes']for y in samples)==x['sampled_group_peak_rss_bytes']
 assert read('logs/'+f"{i:03d}-"+x['label']+'.json')==x
 assert x['environment']['LANG']==x['environment']['LC_ALL']=='C.UTF-8'
 if i>0: assert x['environment']['LEAN_NUM_THREADS']==x['environment']['LEAN_IMPORT_WORKERS']=='1'
 assert i==0 or x['stderr']['bytes']==0
assert c[0]['label']=='install-lean' and c[1]['label']=='lean-version'
flags=['--trust=0','-j1','-M3500','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','--json','-o']
parsed={}
prior=set()
for i,x in enumerate(sources):
 mod=x['module'];src=checkfile(x,'native/'+x['stage_path']);assert src==(p/'inputs'/x['repo_path']).read_bytes()
 assert x['source_audit']['source_scan']=='passed'
 assert all(im.startswith('Init') or im in prior for im in x['imports'])
 prior.add(mod)
 a,b=c[2+2*i:4+2*i]
 assert a['label']==mod+'.source' and a['argv'][1:]==flags+[x['stage_path'][:-5]+'.olean',x['stage_path']]
 assert b['label']==mod+'.native' and b['argv'][1:]==['-v',mod]
 assert (p/b['stdout']['path']).read_text()=='replaying '+mod+'\n'
 out=(p/a['stdout']['path']).read_text()
 reports={}
 for line in out.splitlines():
  j=json.loads(line);assert j['severity']=='information'
  mt=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",j['data'])
  zero=re.fullmatch(r"'([^']+)' does not depend on any axioms",j['data'])
  assert mt or zero,j
  name=(mt or zero).group(1);assert name not in reports
  axioms=[v.strip()for v in mt.group(2).split(',')if v.strip()]if mt else[]
  assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
  reports[name]=axioms
 assert set(reports)==set(x.get('axiom_targets',[])),mod
 if reports:parsed[mod]=reports
 assert r['modules'][mod]['compile_passed'] is True and r['modules'][mod]['native_replay_passed'] is True
 for n,v in r['modules'][mod]['native_files'].items():checkfile(v,'native/'+n)
assert parsed==r['axiom_reports']
assert len(parsed['FinalAudit7269a73'])==14 and len(parsed['FullNamedAudit7269a73'])==68
assert set(parsed['FinalAudit7269a73'])<=set(parsed['FullNamedAudit7269a73'])
t=m['target'];assert (t['packet_index'],t['mode'],t['base'],t['original_index'],t['exponent'],t['cut_exponent'])==(726,'ordinary',16693,518,53,45)
assert t['checkpoint_offsets']==list(range(0,833,32))+[861] and t['encoded_actions']==858 and t['trailing_zero_actions']==3
audit=(p/'native/FinalAudit7269a73.lean').read_text()
orig=(p/'inputs'/m['original_header']['repo_path']).read_text()
checkfile(m['original_header'],'inputs/'+m['original_header']['repo_path'])
assert re.findall(r'0x[0-9a-f]+',orig)==[t['certificate']]*2==re.findall(r'0x[0-9a-f]+',audit)
for exact in ['ordinaryRows[518]? = some 16693','ordinaryCells[518]? = some '+t['certificate'],'test .ordinary 16693 '+t['certificate']+' = true','(searchMode 16693 53 .ordinary).unresolved = 0']:
 assert exact in audit,exact
wall=(datetime.datetime.fromisoformat(r['finished_utc'])-datetime.datetime.fromisoformat(r['started_utc'])).total_seconds()
assert wall<2700
review={'status':'PASSED','session_id':'sess-20261214-0603-a4gm','role':'Authenticate retained 9a73 proof and original run; no Lean rerun','original_source_session':m['source_provenance']['session_id'],'execution_session':r['session_id'],'original_source_commit':m['source_checkpoint'],'original_control_commit':r['control_head'],'takeover_commit':'bf275fa7849e1b99ca7ad9ace4e0ca64684c6232','run':49261198345,'job':151555328281,'artifact':16739280380,'artifact_size':len(zbytes),'artifact_sha256':sha(zbytes),'zip_entries':len(names),'expanded_bytes':12321942,'evidence_entries_rehashed':len(e),'selected_modules':12,'strict_compiles':12,'native_target_replays':12,'installer_commands':1,'version_commands':1,'total_commands':26,'unique_axiom_targets':68,'axiom_report_occurrences':82,'receipt_sha256':sha((p/'receipt.json').read_bytes()),'command_records_sha256':sha((p/'commands.json').read_bytes()),'native_manifest_sha256':sha((p/'native-manifest.json').read_bytes()),'all_native_source_and_object_bytes_rehashed':True,'all_raw_command_streams_and_resource_records_rehashed':True,'all_exact_original_types_checked':True,'standard_axioms_only':True,'resource_policy':policy,'max_sampled_group_rss_bytes':max(x['sampled_group_peak_rss_bytes']for x in c),'max_wait4_rss_bytes':max(x['wait4_peak_rss_bytes']for x in c),'driver_wall_seconds':wall,'whole_H3_proved':False,'stock_verdict':None,'kernel_replay_semantics':r['kernel_replay_semantics'],'errors':[]}
(base/'root-artifact-review.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps(review))
