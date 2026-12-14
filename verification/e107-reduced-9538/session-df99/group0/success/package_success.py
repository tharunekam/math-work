#!/usr/bin/env python3
"""Package a newly authenticated Group0/434 artifact after workspace loss. No Lean execution."""
import argparse, ast, gzip, hashlib, io, json, math, re, tarfile, zipfile
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath

p=argparse.ArgumentParser()
p.add_argument('--group', choices=['0','434'], required=True)
p.add_argument('--actual', type=Path, required=True)
p.add_argument('--reader', type=Path, required=True)
p.add_argument('--zip', type=Path, required=True)
p.add_argument('--out', type=Path, required=True)
a=p.parse_args()
cfg={
 '0':dict(reader='53fd09047061b0ca7f142d01b1822c6a8086c474359ab8d5a1331ea3c1343aba',run=49215516278,workflow=453009188,job=151404930457,artifact=16721478284,head='98b1876804f7b45cf6fa50340a866d4ae684c423',old_report='18c3ff8d57a2725497fd5bdd3e2c7337d7c7022d26fac05d1a1ab31aae5a6936',interval=[0,163],leaves=['leaf00','leaf01','leaf02']),
 '434':dict(reader='65e8cae4babf9433e00ae35ef7b33620a073fdae9c2cc54f48848e2d89e5c4d8',run=49217935260,workflow=453023572,job=151412630839,artifact=16722225076,head='1e84f05dc7c38b3de5ba1bafa76d74f28912b297',old_report='13c3f9a005518d14817c9031155f1cbf5c68a159076d0bf1bdd9a6fe5350e91e',interval=[434,512],leaves=['leaf16','leaf17','leaf18'])
}[a.group]
checks=[]
def need(ok,label):
 checks.append({'check':label,'passed':bool(ok)})
 if not ok: raise ValueError(label)
def sha(b): return hashlib.sha256(b).hexdigest()
def fp(b): return dict(bytes=len(b),sha256=sha(b),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def strict(b):
 def pairs(items):
  d={}
  for k,v in items:
   if k in d: raise ValueError('duplicate JSON key '+k)
   d[k]=v
  return d
 def bad(v): raise ValueError('nonfinite JSON '+v)
 return json.loads(b,object_pairs_hook=pairs,parse_constant=bad)
def encoded(v): return (json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
def read(path):
 need(path.is_file() and not path.is_symlink(),'regular input '+str(path))
 return path.read_bytes()
def safe(n):
 q=PurePosixPath(n)
 need(isinstance(n,str) and n and not q.is_absolute() and q.as_posix()==n and all(x not in ('','.','..') for x in n.split('/')) and '\\' not in n and ':' not in n and not any(ord(c)<32 or ord(c)==127 for c in n),'safe member '+repr(n))
 return n
need(not a.out.exists(),'new output directory')
reader=read(a.reader)
need(sha(reader)==cfg['reader'],'exact frozen authenticator')
pins=ast.literal_eval(next(n.value for n in ast.parse(reader) .body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='PINS' for t in n.targets)))
for name,value in pins.items(): need(sha(read(a.reader.parent/'frozen-gate'/name))==value,'frozen reader pin '+name)
request=strict(read(a.reader.parent/'frozen-gate/source-request.json'))
rbytes=read(a.actual/'independent-audit.json'); r=strict(rbytes)
need(r['auditor_sha256']==cfg['reader'],'actual report auditor')
for key in ['complete','external_artifact_authenticated','stock_sequence_accepted','strict_native_sequence_accepted','full_zip_inventory_authenticated','all_result_checksums_authenticated','group'+a.group+'_closed']: need(r[key] is True,'actual report '+key)
for key in ['new_lean_execution','root_problem_proved','all_990_canonical_leaves_proved','publication_performed']: need(r[key] is False,'bounded scope '+key)
need(r['failure'] is None and r['failed_checks']==0,'zero authentication failures')
for key,value in [('run_id',cfg['run']),('attempt',1),('head_sha',cfg['head']),('job_id',cfg['job']),('artifact_id',cfg['artifact']),('stock_stages',6),('strict_compiler_passes',14),('independent_kernel_passes',14),('exact_type_checks',16),('source_positioned_audit_messages',56),('raw_command_receipts',34),('raw_streams_and_resources',102),('trusted_files',109)]: need(r[key]==value,'actual report '+key)
meta=a.actual/'metadata'
md={n:strict(read(meta/n)) for n in ['run-final.json','jobs-final.json','artifact.json']}
for n in md: need(sha(read(meta/n))==r['metadata_sha256'][n],'external metadata '+n)
run=md['run-final.json']; jobs=md['jobs-final.json']; art=md['artifact.json']
need(run['id']==cfg['run'] and run['run_attempt']==1 and run['head_sha']==cfg['head'] and run['workflow_id']==cfg['workflow'],'external run identity')
need(run['status']=='completed' and run['conclusion']=='success','external run success')
need(jobs['total_count']==len(jobs['jobs'])==1,'single actual job')
job=jobs['jobs'][0]
need(job['id']==cfg['job'] and job['run_id']==cfg['run'] and job['head_sha']==cfg['head'] and job['status']=='completed' and job['conclusion']=='success','external job success and identity')
zh=hashlib.sha256()
with a.zip.open('rb') as f:
 for b in iter(lambda:f.read(1024*1024),b''): zh.update(b)
zsha=zh.hexdigest()
need(art['id']==cfg['artifact'] and art['digest']=='sha256:'+zsha and art['size_in_bytes']==a.zip.stat().st_size and art['expired'] is False,'original external ZIP identity')
need(r['artifact_sha256']==zsha and r['artifact_bytes']==a.zip.stat().st_size,'actual report ZIP binding')
t=a.actual/'authenticated-text'
summary_bytes=read(t/'summary.json'); s=strict(summary_bytes)
need(sha(summary_bytes)==r['summary_sha256'],'actual summary binding')
need(s['complete'] is True and s['failure'] is None and s['group'+a.group+'_closed'] is True and s['stock_sequence_accepted'] is True and s['strict_native_sequence_accepted'] is True,'actual summary acceptance')
for k in ['root_problem_proved','all_990_canonical_leaves_proved','publication_performed']: need(s[k] is False,'actual summary boundary '+k)
need(s['github_sha']==s['driver_checkout_commit']==cfg['head'] and str(s['github_run_id'])==str(cfg['run']) and str(s['github_run_attempt'])=='1','actual summary run binding')
need(s['scope']==request['scope'] and s['candidate_sources']==request['stages'] and s['validation_sources']==request['validation_sources'],'candidate and scope inventory')
need(s['inputs_before']==s['inputs_after'] and len(s['inputs_before'])==109,'109 unchanged trusted inputs')
need(s['runtime']==strict(read(t/'runtime.json')),'actual runtime binding')
for k in ['compiler_sha256','lake_sha256','leanchecker_sha256','lake_manifest_sha256','mathlib_commit']: need(s['runtime'][k]==request['runtime'][k],'pinned runtime '+k)
need(s['runtime']['formal_commit']==request['runtime']['commit'] and request['runtime']['lean_commit'] in s['runtime']['version'],'runtime compiler commit')
for f,n in [('driver_sha256','source-check.py'),('request_sha256','source-request.json'),('workflow_sha256','source-workflow.yml')]: need(s[f]==pins[n],'executed control '+f)
for n,k in [('authentication-checks.json.gz','checks_log_sha256'),('full-zip-member-identities.json.gz','full_zip_inventory_sha256'),('zip-entry-inventory.json.gz','zip_entry_inventory_sha256'),('member-identities.json.gz','member_inventory_sha256')]: need(sha(read(t/n))==r[k],'complete frozen-reader inventory '+n)
cl=strict(gzip.decompress(read(t/'authentication-checks.json.gz')))
need(len(cl)==r['checks'] and len(cl)>10000 and all(x['passed'] is True for x in cl),'complete passing authentication check log')
texts=strict(read(t/'text-identities.json'))
need(len(texts)==r['retained_text_files'] and len({x['path'] for x in texts})==len(texts),'retained original text inventory')
full=strict(gzip.decompress(read(t/'full-zip-member-identities.json.gz')))
need(len(full)==r['zip_files'] and len({x['path'] for x in full})==len(full),'full ZIP file inventory')
fullmap={x['path']:x for x in full}; prefix=r['result_zip_prefix']
with zipfile.ZipFile(a.zip) as z:
 need(len(z.infolist())==r['zip_members'],'ZIP entry count')
 need(set(x.filename for x in z.infolist() if not x.is_dir())==set(fullmap),'ZIP full file-name inventory')
 for row in texts:
  name=safe(row['path']); data=read(t/name)
  need(fp(data)=={k:row[k] for k in ['bytes','sha256','git_blob']},'retained identity '+name)
  need(data==z.read(prefix+name),'original ZIP text bytes '+name)
  need(fp(data)=={k:fullmap[prefix+name][k] for k in ['bytes','sha256','git_blob']},'full inventory text binding '+name)
commands=s['commands']; need(len(commands)==34 and len({c['label'] for c in commands})==34,'34 distinct actual commands')
raw_expected={'raw/'+c['label']+'.'+suffix for c in commands for suffix in ['json','stdout','stderr','resources']}
need({x['path'] for x in texts if x['path'].startswith('raw/')}==raw_expected,'all 34 receipts and 102 raw streams')
for c in commands:
 label=c['label']; need(strict(read(t/('raw/'+label+'.json')))==c,'raw command receipt '+label)
 need(c['completed'] is True and c['exit_code']==0 and type(c['seconds']) in (int,float) and math.isfinite(c['seconds']) and c['seconds']>0,'successful measured command '+label)
 for suffix in ['stdout','stderr','resources']:
  rel='raw/'+label+'.'+suffix
  need(c[suffix]==rel and sha(read(t/rel))==c[suffix+'_sha256'],'actual raw command stream '+rel)
 resource=read(t/c['resources']).decode()
 need(re.findall(r'(?m)^\s*Exit status: (\d+)\s*$',resource)==['0'],'actual GNU time exit '+label)
 rss=re.findall(r'(?m)^\s*Maximum resident set size \(kbytes\): (\d+)\s*$',resource)
 need(len(rss)==1 and int(rss[0])>0,'actual GNU time RSS '+label)
need(list(s['stock'])==['root','quadrant','intermediate']+cfg['leaves'] or set(s['stock'])==set(['root','quadrant','intermediate']+cfg['leaves']),'six actual stock stages')
for row in request['stages']:
 state=s['stock'][row['id']]; vb=read(t/('stock/'+row['id']+'/verdict.json')); v=strict(vb)
 need(state['accepted'] is True and v==state['verdict'] and sha(vb)==state['verdict_sha256'] and v['ok'] is True and v['errors']==[],'genuine stock verdict '+row['id'])
 need(all(v.get(k)==x for k,x in row['expected'].items()) and len(v.get('hypotheses',[]))==row['hypothesis_count'],'exact stock contract '+row['id'])
 need(set(state['axioms'])<= {'propext','Classical.choice','Quot.sound'},'allowed stock axioms '+row['id'])
need(len(s['native'])==14 and len(s['native_canonical_inputs'])==6,'14 native modules and six genuine canonical seeds')
for module,state in s['native'].items():
 need(state['complete'] is True,'complete native module '+module)
 for stage in ['compiler','kernel']: need(state[stage]['completed'] is True and state[stage]['exit_code']==0,'native '+stage+' '+module)
 need(read(t/state['kernel']['stdout']).decode().strip()=='replaying '+module and read(t/state['kernel']['stderr'])==b'','actual independent kernel replay '+module)
 need(read(t/state['compiler']['stderr'])==b'','native compiler stderr '+module)
need(len(r['public_axiom_reports'])==28 and all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in r['public_axiom_reports']),'28 allowed public axiom reports')
closed=request['validation_sources'][-1]; exact=request['audits'][-1]['examples'][-1]
need(closed['id']=='close_group' and closed['hypothesis_count']==0 and exact['type']==closed['target'] and exact['term']=='E107Group'+a.group+'Df99.closed' and '→' not in exact['type'],'exact unconditional group closure')
need(any(x['name']==exact['term'] for x in r['public_axiom_reports']),'actual closure axiom report')
derived={'authentication-checks.json.gz','full-zip-member-identities.json.gz','zip-entry-inventory.json.gz','member-identities.json.gz','text-identities.json'}
text_files={f.relative_to(t).as_posix():f for f in t.rglob('*') if f.is_file()}
need(set(text_files)=={x['path'] for x in texts}|derived,'exact compact authenticated-text whitelist')
originals={'independent-audit.json':a.actual/'independent-audit.json'}
for name,f in text_files.items(): originals['authenticated-text/'+safe(name)]=f
for f in meta.rglob('*'):
 need(not f.is_symlink(),'no metadata symlink '+str(f))
 if f.is_file(): originals['metadata/'+safe(f.relative_to(meta).as_posix())]=f
for name in ['authenticate.stdout','authenticate.stderr','authenticator-execution.json']:
 if (a.actual/name).exists(): originals[name]=a.actual/name
if 'authenticate.stdout' in originals:
 want={k:r[k] for k in ['status','complete','external_artifact_authenticated','failure','checks']}
 need(strict(read(originals['authenticate.stdout']))==want,'captured actual authenticator stdout')
if 'authenticate.stderr' in originals: need(read(originals['authenticate.stderr'])==b'','captured actual authenticator stderr')
data={name:read(f) for name,f in sorted(originals.items())}
need(all(len(v)<=16*1024*1024 for v in data.values()),'text-only member size bound')
manifest=[{'path':name,**fp(value)} for name,value in data.items()]
def archive_bytes():
 buffer=io.BytesIO()
 with gzip.GzipFile(filename='',mode='wb',fileobj=buffer,compresslevel=9,mtime=0) as gz:
  with tarfile.open(fileobj=gz,mode='w',format=tarfile.PAX_FORMAT) as tar:
   for name,value in data.items():
    info=tarfile.TarInfo(name); info.size=len(value); info.mode=0o644; info.uid=info.gid=info.mtime=0; info.uname=info.gname=''
    tar.addfile(info,io.BytesIO(value))
 return buffer.getvalue()
archive=archive_bytes(); need(archive==archive_bytes(),'byte-reproducible deterministic evidence archive')
with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as tar:
 need(tar.getnames()==list(data),'exact sorted tar whitelist')
 for info in tar.getmembers():
  need(info.isfile() and info.mode==0o644 and info.uid==info.gid==info.mtime==0 and info.uname==info.gname=='','canonical tar metadata '+info.name)
  need(tar.extractfile(info).read()==data[info.name],'unchanged archived original bytes '+info.name)
for name,f in originals.items(): need(read(f)==data[name],'original input unchanged '+name)
observed=datetime.now(timezone.utc).isoformat()
review={'schema':'e107-group'+a.group+'-recovered-success-packaging-review-v1','observed_utc':observed,'passed':True,'checks':len(checks),'failed_checks':0,'check_log':checks,'actual_new_report':fp(rbytes),'actual_reader_sha256':cfg['reader'],'prior_observed_report_sha256_not_recreated':cfg['old_report'],'lost_old_success_package_recreated':False,'actual_report_bytes_preserved':True,'raw_original_bytes_preserved':True,'new_lean_execution':False,'whole_zip_reauthentication_repeated_by_packager':False,'scope':'Independent bounded receipt and packaging confirmation following the unchanged frozen reader; complete frozen-reader check log and ZIP inventories are preserved.'}
completion={'schema':'e107-group'+a.group+'-success-recovery-v1','status':'AUTHENTICATED_GROUP_SUCCESS_READY_FOR_DURABLE_RECORD','session':'sess-20261214-0410-df99','run_id':cfg['run'],'attempt':1,'workflow_id':cfg['workflow'],'job_id':cfg['job'],'activation_commit':cfg['head'],'artifact_id':cfg['artifact'],'artifact_bytes':a.zip.stat().st_size,'artifact_sha256':zsha,'artifact_api_url':art['url'],'archive_download_url':art['archive_download_url'],'artifact_expires_at':art['expires_at'],'actual_new_report':fp(rbytes),'actual_reader_sha256':cfg['reader'],'prior_report_sha256_historical_only':cfg['old_report'],'exact_closed_declaration':exact,'case_interval_half_open':cfg['interval'],'counts':{'stock':6,'native_compiler':14,'independent_kernel':14,'exact_types':16,'public_axiom_reports':28,'raw_commands':34,'raw_streams_and_resources':102,'trusted_inputs':109},'evidence_archive':fp(archive),'evidence_files':len(manifest),'evidence_uncompressed_bytes':sum(x['bytes'] for x in manifest),'new_lean_execution':False,'root_problem_proved':False,'all_990_canonical_leaves_proved':False,'publication_performed':False,'ownership_release_condition':'Only after this exact new package is durably pushed and read back by the Git steward.'}
replay=['python',str(a.reader),str(a.zip),'--metadata',str(meta),'--repository','<read-only math-work Git repository containing activation>','--activation-commit',cfg['head'],'--run-id',str(cfg['run']),'--attempt','1','--workflow-id',str(cfg['workflow']),'--job-id',str(cfg['job']),'--artifact-id',str(cfg['artifact']),'--report','<new report path>','--text-output','<new authenticated-text directory>']
a.out.mkdir(parents=True)
outputs={'authenticated-evidence.tar.gz':archive,'EVIDENCE_MANIFEST.json':encoded(manifest),'bounded-confirmation.json':encoded(review),'COMPLETION.json':encoded(completion),'package_success.py':Path(__file__).read_bytes(),'REPLAY.json':encoded({'command_template':replay,'performed_by_packager':False,'artifact_download_tool':'mcp__codex_apps__github_download_workflow_artifact','artifact_download_arguments':{'repo_full_name':'tharunekam/math-work','artifact_id':cfg['artifact']}})}
outputs['README.md']=('''# Recovered Group%s authenticated success evidence

This package preserves a NEW successful execution of the unchanged frozen artifact reader against the original GitHub workflow artifact. The prior scratch workspace, prior report bytes, and unpublished success archive were lost. Their historical report identity is recorded only as a prior observation; this package does not claim to recreate those bytes or timestamps.

The complete new report, final external metadata, unchanged original raw text, all 34 command receipts and 102 stdout/stderr/resource streams, runtime/control invariants, full ZIP inventories, and complete frozen-reader authentication check log are retained byte for byte in `authenticated-evidence.tar.gz`. `EVIDENCE_MANIFEST.json` gives every archived member's size, SHA256, and Git blob identity. Full original ZIP and native object duplication are excluded; `COMPLETION.json` identifies the original artifact and expiry for retrieval.

The exact unconditional group declaration and half-open case interval are in `COMPLETION.json`. Six stock stages, 14 native compiler passes, 14 independent kernel replays, 16 exact types, and 28 public axiom reports are authenticated. Other group/quadrant/root premises remain explicit. This package claims neither the complete root theorem nor all 990 leaves nor upstream publication.

`package_success.py` makes an independent bounded raw-receipt and byte-preserving packaging check. It does not rerun Lean or replace the frozen reader's full acceptance analysis. `REPLAY.json` supplies a replay template; any captured actual authenticator execution files are preserved in the archive. The unchanged stock checker retains at most its last 6000 inner-log characters; complete outer streams are retained.

No ownership release is represented as durable until the Git steward pushes and reads back this exact package.
'''%a.group).encode()
for name,value in outputs.items(): (a.out/name).write_bytes(value)
package_manifest=[{'path':name,**fp(value)} for name,value in sorted(outputs.items())]
(a.out/'PACKAGE_INVENTORY.json').write_bytes(encoded(package_manifest))
(a.out/'SHA256SUMS').write_text(''.join(sha(f.read_bytes())+'  '+f.name+'\n' for f in sorted(a.out.iterdir()) if f.is_file() and f.name!='SHA256SUMS'))
print(json.dumps({'status':'FROZEN_NEW_AUTHENTICATED_SUCCESS_PACKAGE','group':a.group,'checks':len(checks),'actual_report_sha256':sha(rbytes),'archive_sha256':sha(archive),'files':len(list(a.out.iterdir())),'package_inventory_sha256':sha((a.out/'PACKAGE_INVENTORY.json').read_bytes())},sort_keys=True))

