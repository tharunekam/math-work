#!/usr/bin/env python3
"""Independently bind the fixed two-sibling hosted run without extracting objects."""
from pathlib import Path,PurePosixPath
import argparse,datetime,hashlib,importlib.util,json,re,stat,subprocess,sys,zipfile
sys.dont_write_bytecode=True
p=argparse.ArgumentParser();p.add_argument('--directory',required=True);p.add_argument('--repository',required=True);p.add_argument('--run',required=True,type=int);p.add_argument('--activation',required=True);p.add_argument('--source',required=True);p.add_argument('--attempt',type=int,default=1);a=p.parse_args()
D=Path(a.directory).resolve();R=Path(a.repository).resolve();S=R/'verification/erdos128/session-82f0/shards';H=R/'verification/erdos128/session-82f0/harness'
def bind(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def bound(x):return {k:x[k] for k in ['bytes','sha256','git_blob']}
def read(p):return json.loads(Path(p).read_bytes())
def dump(p,x):p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes((json.dumps(x,indent=2,sort_keys=True)+'\n').encode())
def show(c,path):return subprocess.check_output(['git','show',c+':'+path],cwd=R)
def reqok(data,x):assert bind(data)==bound(x)
def safe(s):
 assert isinstance(s,str) and s and not any(c in s for c in ['\\',':']) and not s.startswith('/') and all(c not in ['','.','..'] for c in s.split('/'));return s
# Import only the already-reviewed code whose exact bytes equal the immutable hosted control.
for parent,names in [(H,['common.py','pins.json','run.py','prepare.py']),(S,['bundles.py','assemble.py','artifact_index.py','download_bundles.py','control.py','final_receipt.py'])]:
 for n in names:assert (parent/n).read_bytes()==show(a.activation,str((parent/n).relative_to(R)))
sys.path.insert(0,str(S));import bundles as B
active=read(S/'active.json');assert (S/'active.json').read_bytes()==show(a.activation,str((S/'active.json').relative_to(R)))
pp=R/active['plan']['path'];reqok(pp.read_bytes(),active['plan']);assert pp.read_bytes()==show(a.activation,active['plan']['path']);plan=B.validate_plan(read(pp));assert plan['source_commit']==a.source
identity={'run_id':str(a.run),'run_attempt':str(a.attempt),'control_commit':a.activation,'workspace':'/home/runner/work/math-work/math-work'}
jobs=read(D/'github-jobs.json')['jobs'];assert {j['name'] for j in jobs}=={'shards (left)','shards (right)','assembly'}
assert all(j['status']=='completed' and j['conclusion']=='success' and j['run_id']==a.run for j in jobs)
artifacts=read(D/'github-artifacts.json')['artifacts'];suffix=f'-{a.run}-{a.attempt}';expected={'e12882-'+k+suffix:k for k in ['receipt-left','objects-left','receipt-right','objects-right','final-receipt','final-objects']};selected={x['name']:x for x in artifacts if x['name'] in expected};assert set(selected)==set(expected)
zipmeta={};members={};zs={};apimap={}
for name,meta in selected.items():
 assert not meta['expired'] and meta['workflow_run']['id']==a.run and meta['workflow_run']['head_sha']==a.activation and 0<meta['size_in_bytes']<100000000
 key=expected[name];path=D/'archives'/(str(meta['id'])+'.zip');assert path.stat().st_size==meta['size_in_bytes'];h=hashlib.sha256()
 with path.open('rb') as f:
  while c:=f.read(1048576):h.update(c)
 assert meta['digest']=='sha256:'+h.hexdigest();z=zipfile.ZipFile(path);zs[key]=z;mm={};seen=set();total=0
 for info in z.infolist():
  rel=safe(info.filename.rstrip('/') if info.is_dir() else info.filename);assert rel not in seen;seen.add(rel)
  assert not info.flag_bits&1 and stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG,stat.S_IFDIR)
  if info.is_dir():continue
  total+=info.file_size;assert 0<=info.file_size<=256000000 and total<=512000000
  hs=hashlib.sha256();gb=hashlib.sha1(b'blob '+str(info.file_size).encode()+b'\0');count=0
  with z.open(info) as f:
   while c:=f.read(1048576):hs.update(c);gb.update(c);count+=len(c)
  assert count==info.file_size;mm[rel]={'bytes':count,'sha256':hs.hexdigest(),'git_blob':gb.hexdigest(),'compressed_bytes':info.compress_size}
 members[key]=mm;apimap[key]=meta;zipmeta[key]={'artifact_id':meta['id'],'artifact_name':name,'bytes':path.stat().st_size,'sha256':h.hexdigest(),'file_count':len(mm)}
 if key in ('receipt-left','receipt-right','final-receipt'):
  assert total<10000000
  for rel in mm:
   assert not rel.endswith('.olean');dest=D/'raw'/key/rel;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(z.read(rel));reqok(dest.read_bytes(),mm[rel])
def produced_index(key,prefix,objkey,objprefix,omitted=None):
 z=zs[key];name=prefix+'original-produced-SHA256SUMS';rows={};missing={};omitted=omitted or {}
 for line in z.read(name).decode().splitlines():
  sha,rel=line.split('  ',1);safe(rel);assert rel not in rows;rows[rel]=sha
  if prefix+rel in members[key]:assert members[key][prefix+rel]['sha256']==sha
  elif rel.startswith('objects/') and objprefix+rel[len('objects/'):] in members[objkey]:assert members[objkey][objprefix+rel[len('objects/'):]]['sha256']==sha
  else:
   assert rel in omitted and omitted[rel]['sha256']==sha;missing[rel]=omitted[rel]
 expected_paths={x[len(prefix):] for x in members[key] if x.startswith(prefix) and x!=name}
 expected_paths|={('objects/'+x[len(objprefix):]) for x in members[objkey] if x.startswith(objprefix) and x[len(objprefix):].endswith('.olean')}
 expected_paths|=set(omitted)
 assert set(rows)==expected_paths
 return missing
profiles={};checked={};canonical={};runtime_key=None
for role in ['left','right']:
 key='receipt-'+role;okey='objects-'+role;rr=D/'raw'/key;bundle=read(rr/'bundle.json');spec=B.shard_spec(plan,role)
 assert bundle['identity']==identity and bundle['shard_id']==role and bundle['plan']==bind(pp.read_bytes()) and bundle['cell_ids']==spec['cell_ids'] and not bundle['whole_domain_binding'] and not bundle['reserved_guard_audit_objects_exported'] and bundle['registered_stock_verdict'] is None
 entries=bundle['receipt_files'];paths=[e['path'] for e in entries];assert len(paths)==len(set(paths)) and set(paths)|{'bundle.json','receipt-SHA256SUMS'}==set(members[key])
 for e in entries:reqok(zs[key].read(e['path']),e)
 index=''.join(members[key][q]['sha256']+'  '+q+'\n' for q in sorted(members[key]) if q!='receipt-SHA256SUMS');assert zs[key].read('receipt-SHA256SUMS')==index.encode()
 assert (rr/'plan.json').read_bytes()==pp.read_bytes()
 for n in ['run.py','prepare.py','common.py','pins.json']:assert (rr/'control/harness'/n).read_bytes()==show(a.activation,str((H/n).relative_to(R)))
 for q in (rr/'control/shards').glob('*.py'):assert q.read_bytes()==show(a.activation,str((S/q.name).relative_to(R)))
 request=read(rr/'evidence/request.json');assert (rr/'evidence/request.json').read_bytes()==show(a.activation,spec['request']['path']);assert request['source_tree']==subprocess.check_output(['git','rev-parse',a.source+'^{tree}'],cwd=R).decode().strip()
 for e in request['modules']+request.get('data',[]):reqok(show(a.source,e['path']),e)
 auth=B.authenticate_proof(rr/'evidence',plan,spec,identity);assert auth==bundle['authentication'];ea=B.authenticate_environment(rr/'environment',read(rr/'evidence/runtime.json'));assert ea==bundle['environment_authentication']
 assert runtime_key is None or runtime_key==auth['runtime_identity'];runtime_key=auth['runtime_identity']
 om=read_json=json.loads(zs[okey].read('manifest.json'));assert om=={'schema_version':1,'shard_id':role,'identity':identity,'bundle':bind((rr/'bundle.json').read_bytes()),'objects':bundle['objects']}
 assert [x['module'] for x in bundle['objects']]==spec['exports']
 assert set(members[okey])=={'manifest.json'}|{'objects/'+B.module_path(n) for n in spec['exports']}
 for e in bundle['objects']:
  n=e['module'];assert bound(e)==auth['objects'][n] and bound(members[okey]['objects/'+B.module_path(n)])==bound(e)
  if n in canonical:assert canonical[n]==bound(e)
  canonical[n]=bound(e)
 v=read(rr/'evidence/verdict.json');cmds=read(rr/'evidence/commands.json');objects={e['module']:bound(e) for e in v['objects']};omitted={'objects/E128Expected82f0.olean':objects['E128Expected82f0']}
 missing=produced_index(key,'evidence/',okey,'objects/',omitted)
 # Every environment file is preserved; its original complete index stays complete.
 ei={}
 for line in (rr/'environment/SHA256SUMS').read_text().splitlines():
  sha,rel=line.split('  ',1);safe(rel);assert rel not in ei and members[key]['environment/'+rel]['sha256']==sha;ei[rel]=sha
 assert set(ei)=={n[len('environment/'):] for n in members[key] if n.startswith('environment/') and n!='environment/SHA256SUMS'}
 profiles[role]={'modules':[{'module':e['module'],**bound(e),'seconds':{s['kind']:cmds[s['command_index']]['seconds'] for s in v['stages'] if s['module']==e['module']},'exported_object_bytes_independently_verified':e['module']!='E128Expected82f0'} for e in v['objects']],'guard_object_not_exported':missing,'guard_proof_commands_and_original_index_authenticated':True}
 checked[role]={'request':bind((rr/'evidence/request.json').read_bytes()),'verdict':bind((rr/'evidence/verdict.json').read_bytes()),'named_axioms':v['named_axioms'],'bundle':bind((rr/'bundle.json').read_bytes()),'objects':bundle['objects']}
assert sorted(canonical)==plan['assembly']['imported_modules']
# Independently authenticate the final newly compiled parent and fresh literal guard.
k='final-receipt';f=D/'raw'/k;z=zs[k];fm=read(f/'receipt-manifest.json');assert fm['kind']=='E128_TWO_SHARD_FINAL_RAW_RECEIPT' and fm['compiled_objects_included'] is False and fm['registered_stock_verdict'] is None
assert {e['path'] for e in fm['files']}|{'receipt-manifest.json'}==set(members[k]) and len(fm['files'])+1==len(members[k])
for e in fm['files']:reqok(z.read(e['path']),e)
spec=plan['assembly'];request=read(f/'proof/request.json');reqok((f/'proof/request.json').read_bytes(),spec['request']);assert (f/'proof/request.json').read_bytes()==show(a.activation,spec['request']['path']);names=B.validate_request(plan,spec,request,assembly=True)
runtime=read(f/'proof/runtime.json');assert (f/'proof/runtime.json').read_bytes()==(f/'environment/runtime.json').read_bytes();B.authenticate_environment(f/'environment',runtime);assert B.runtime_identity(runtime)==runtime_key
v=read(f/'proof/verdict.json');assert v['status']=='passed' and v['identity']==identity and v['source_commit']==a.source and v['plan']==bind(pp.read_bytes()) and v['request']==bind((f/'proof/request.json').read_bytes()) and v['runtime']==bind((f/'proof/runtime.json').read_bytes()) and v['whole_domain_binding'] is False and v['registered_stock_verdict'] is None
imp=read(f/'proof/import-authentication.json');assert imp==v['imports'] and imp['identity']==identity and imp['plan']==bind(pp.read_bytes()) and imp['runtime_identity']==runtime_key and imp['cell_ids']==['baseline:28','baseline:29'] and not imp['whole_domain_binding'];assert {x['module']:bound(x) for x in imp['objects']}==canonical
for role,entry in zip(['left','right'],imp['shards']):assert entry=={'shard_id':role,'bundle':checked[role]['bundle'],'cell_ids':[f'baseline:{28 if role=="left" else 29}']}
for role in ['left','right']:assert (f/f'imported-bundles/{role}.json').read_bytes()==(D/'raw'/('receipt-'+role)/'bundle.json').read_bytes()
commands,streams,labels=B.raw_commands(f/'proof');build=Path(identity['workspace'])/'e128-final-proof/objects';repo=Path(identity['workspace'])/'control';newnames=names+['E128Expected82f0'];sources=request['modules']+request.get('data',[])
expected_labels=['compiler-version','control-commit','source-commit']+[f'source-{i:03d}' for i in range(len(sources))]+[prefix+n for n in newnames for prefix in ['compile-','kernel-']]+['named-axioms'];assert [c['label'] for c in commands]==expected_labels
B.check_command(commands[0],[runtime['compiler'],'--version'],build,1800);assert runtime['compiler_version']==streams[0][0].decode().strip()
for label,argv,value in [('control-commit',['git','rev-parse','HEAD'],a.activation),('source-commit',['git','rev-parse',a.source+'^{commit}'],a.source)]:
 i=labels[label];B.check_command(commands[i],argv,repo,1800);assert streams[i][0].decode().strip()==value
assert len(v['sources'])==len(sources)
for i,(e,s) in enumerate(zip(sources,v['sources'])):
 assert e['path']==s['path'] and bound(e)==bound(s);data=show(a.source,e['path']);reqok(data,e);assert (f/'proof'/s['snapshot']).read_bytes()==data;ci=labels[f'source-{i:03d}'];B.check_command(commands[ci],['git','show',a.source+':'+e['path']],repo,60);assert streams[ci][0]==data
assert v['contract']=={'module':'E128Expected82f0',**bound(request['contract'])};reqok((f/'proof/objects/E128Expected82f0.lean').read_bytes(),request['contract']);assert (f/'proof/objects/E128Expected82f0.lean').read_bytes()==request['contract']['content'].encode()
expected_stages=[(kind,n) for n in newnames for kind in ['strict_compile','fresh_kernel']];assert [(s['kind'],s['module']) for s in v['stages']]==expected_stages and [o['module'] for o in v['objects']]==newnames
for s in v['stages']:
 n=s['module'];i=s['command_index'];assert s['exit']==0;argv=[runtime['compiler'],'-j1','-DElab.async=false','-DwarningAsError=true','-o',B.module_path(n),B.module_path(n,'.lean')] if s['kind']=='strict_compile' else [runtime['checker'],'--verbose',n];B.check_command(commands[i],argv,build,request['compile_timeout_seconds'] if s['kind']=='strict_compile' else request['kernel_timeout_seconds']);assert commands[i]['label']==('compile-' if s['kind']=='strict_compile' else 'kernel-')+n
 if s['kind']=='strict_compile':assert not B.DIAGNOSTIC.search(b''.join(streams[i]))
allobjects={**canonical,**{e['module']:bound(e) for e in v['objects']}};fo=members['final-objects'];assert {x for x in fo if x.endswith('.olean')}=={B.module_path(n) for n in allobjects}
for n,b in allobjects.items():assert bound(fo[B.module_path(n)])==b
for n in newnames+['E128AxiomAudit82f0']:
 path=B.module_path(n,'.lean');assert zs['final-objects'].read(path)==(f/'proof/objects'/path).read_bytes()
assert set(fo)=={B.module_path(n) for n in allobjects}|{B.module_path(n,'.lean') for n in newnames+['E128AxiomAudit82f0']}
targets=request['theorems']+['E128Expected82f0.exact_type'];audit=''.join('import '+n+'\n' for n in plan['assembly']['imported_modules']+newnames)+'\n'.join('#print axioms '+n for n in targets)+'\n';reqok(audit.encode(),v['audit_source']);assert (f/'proof/objects/E128AxiomAudit82f0.lean').read_bytes()==audit.encode();i=labels['named-axioms'];B.check_command(commands[i],[runtime['compiler'],'-j1','-DElab.async=false','-DwarningAsError=true','E128AxiomAudit82f0.lean'],build,request['compile_timeout_seconds']);B.check_axioms(b''.join(streams[i]),targets,v['named_axioms']);produced_index(k,'proof/','final-objects','')
ai=read(f/'artifact-index.json');assert ai['identity']==identity and ai['repository']=='tharunekam/math-work' and ai['run']['head_sha']==a.activation and ai['run']['id']==a.run
assert set(ai['artifacts'])=={'receipt-left','objects-left','receipt-right','objects-right'}
for key,meta in ai['artifacts'].items():
 for field in ['id','name','size_in_bytes','digest']:assert meta[field]==apimap[key][field]
download=read(f/'download-report.json');assert download['identity']==identity and download['original_zip_digests_matched'] is True and len(download['artifacts'])==4
for item in download['artifacts']:
 key=next(k for k,m in zipmeta.items() if m['artifact_id']==item['artifact_id']);assert item['zip_sha256']==zipmeta[key]['sha256'] and item['zip_bytes']==zipmeta[key]['bytes'] and item['original_zip_digest_matched'] is True;assert {x['path']:{k:x[k] for k in ['bytes','sha256']} for x in item['members']}=={n:{k:val[k] for k in ['bytes','sha256']} for n,val in members[key].items()}
receipt={'status':'AUTHENTICATED_TWO_SIBLING_IMPORT_PREFLIGHT_PASS','observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'run_id':a.run,'activation_head':a.activation,'source_commit':a.source,'plan':bind(pp.read_bytes()),'artifacts':zipmeta,'jobs':[{'id':j['id'],'name':j['name']} for j in jobs],'shards':checked,'final_verdict':bind((f/'proof/verdict.json').read_bytes()),'final_named_axioms':v['named_axioms'],'exact_imported_module_count':len(canonical),'shared_dependency_module_count':len(set(plan['shards'][0]['exports']) & set(plan['shards'][1]['exports'])),'exact_cell_ids':['baseline:28','baseline:29'],'parent_rows':32,'full_donor_asserted':False,'registered_stock_verdict':None,'scope':'Actual sibling leaves28/29 transported as exact checked objects; final parent has eleven shared branch premises. Generic split helper and literal child/parent guards passed; no full tree or donor result.','original_zip_digests_and_all_exported_objects_independently_verified':True,'reserved_shard_guard_objects_omitted_as_designed':True,'omitted_shard_guard_hashes_authenticated_against_original_indexes_and_raw_gate_commands':True,'fresh_final_guard_object_independently_verified':True,'authenticator':bind(Path(__file__).read_bytes())}
profiles['final']={'modules':[{'module':e['module'],**bound(e),'seconds':{s['kind']:commands[s['command_index']]['seconds'] for s in v['stages'] if s['module']==e['module']}} for e in v['objects']]}
dump(D/'authenticated-receipt.json',receipt);dump(D/'timing-and-object-profile.json',profiles);print(json.dumps(receipt,indent=2))
