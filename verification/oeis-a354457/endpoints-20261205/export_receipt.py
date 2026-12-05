import hashlib,io,json,pathlib,subprocess,sys,urllib.request,zipfile
import base64,os
work=pathlib.Path(os.environ["GITHUB_WORKSPACE"])
a={'artifact':json.loads((work/'metadata.json').read_bytes()),'role':'reconciliation','run_id':47507120541,'worker':'174561dd2e2281deda9e69ea5f480b1e967ab17b','job_id':145633843760,'conclusion':'success','upstream':'c1440a4e5b08a375d595e89f5d9a70391b4fb175','root':str(work)}
m=a['artifact'];assert m['id']==15929970074 and m['size_in_bytes']==9536 and m['digest']=='sha256:4a8f459d20e36536e05d50f95600d9277ceaa3c3200c2ef48c893064dbcf7c22'
run=m['workflow_run'];assert run['id']==a['run_id'] and run['head_sha']==a['worker'] and not m['expired']
source_sha=lambda b:hashlib.sha256(b).hexdigest()
zipped=(work/'endpoint.zip').read_bytes()
assert source_sha(zipped)==m['digest'].removeprefix('sha256:') and len(zipped)==m['size_in_bytes']
p=pathlib.Path(a['root'])/('w68-a354457-endpoints-run-'+str(run['id']));raw=p/'raw';raw.mkdir(parents=True,exist_ok=True);(p/'artifact.zip').write_bytes(zipped);filemap={}
with zipfile.ZipFile(io.BytesIO(zipped)) as arch:
 for entry in arch.infolist():
  if entry.is_dir():continue
  name=pathlib.PurePosixPath(entry.filename);assert not name.is_absolute() and '..' not in name.parts and str(name) not in filemap
  dest=raw/name;dest.parent.mkdir(parents=True,exist_ok=True);b=arch.read(entry);dest.write_bytes(b);filemap[str(name)]={'sha256':source_sha(b),'bytes':len(b)}
def read(n):
 f=raw/n
 return json.loads(f.read_bytes()) if f.is_file() else {}
base=read('receipt.json');end=read('endpoint-receipt.json');official=read('root-verdict.json');issues=[];commands=[]
for tag,report in [('inherited',base),('endpoints',end)]:
 if report.get('accepted') is not True:issues.append({'task':tag,'error':report.get('error','Missing positive receipt')})
 if report.get('worker_commit')!=a['worker'] or report.get('upstream_commit')!=a['upstream'] or str(report.get('run_id'))!=str(run['id']):issues.append({'task':tag,'error':'Unexpected pinned commit or run'})
 for cmd in report.get('commands',[]):
  streams={k:(raw/cmd[k]).read_text() if (raw/cmd[k]).is_file() else None for k in ('stdout','stderr')}
  rec={'phase':tag,'name':cmd['name'],'argv':cmd['argv'],'cwd':cmd['cwd'],'exit':cmd['exit'],**streams};commands.append(rec)
  if cmd['exit'] or any(i is None for i in streams.values()):issues.append(rec)
if not official.get('ok') or official.get('verdict')!='accepted' or official.get('target')!='type_of% @OMA.S_oeis_a354457.main' or official.get('prerequisite')!='statements/oeis-a354457.lean':issues.append({'official':official})
names={'A354457Endpoints.'+x for x in ['a_zero','b_zero','a_one','b_one','eq_iff_ne_one']};ax=end.get('axioms',{})
if set(ax)!=names or any(not set(value)<={'propext','Classical.choice','Quot.sound'} for value in ax.values()):issues.append({'endpoint_axioms':ax})
for k in ['Endpoints.lean','CheckEndpoints.lean']:
 data=(work/'pinned'/'verification/oeis-a354457/endpoints-20261205'/k).read_bytes()
 if end.get('source_sha256',{}).get(k)!=source_sha(data):issues.append({'source':k,'expected':source_sha(data),'actual':end.get('source_sha256',{}).get(k)})
if end.get('prior_receipt_sha256')!=filemap.get('receipt.json',{}).get('sha256'):issues.append({'error':'Missing parent receipt digest'})
if any(cmd['exit'] for cmd in commands):issues.append({'error':'Nonzero command'})
record={'run_id':run['id'],'job_id':a['job_id'],'run_url':'https://github.com/tharunekam/math-work/actions/runs/'+str(run['id']),'job_conclusion':a['conclusion'],'artifact_id':m['id'],'artifact_sha256':source_sha(zipped),'archive_bytes':len(zipped),'upstream':a['upstream'],'worker':a['worker'],'files':filemap,'prior_receipt':base,'endpoint_receipt':end,'official_verdict_text':(raw/'root-verdict.json').read_text() if (raw/'root-verdict.json').exists() else None,'commands':commands,'validation_failures':issues}
f=p/'validated-receipt.json';f.write_text(json.dumps(record,sort_keys=True,separators=(',',':'),ensure_ascii=False)+'\n');print('RESULT',f,source_sha(f.read_bytes()),'archive+',m['id'],len(zipped),source_sha(zipped),'files',len(filemap));print('EXITS',[(x['name'],x['exit']) for x in commands]);print('ERRORS',str(issues)[:3000]);print('AXIOMS',ax)

assert not issues, issues
assert commands and all(c['exit']==0 for c in commands)
for label, data in [('W68ZIP',zipped),('W68RECEIPT',f.read_bytes())]:
 enc=base64.b64encode(data).decode('ascii')
 print(label+'-SHA256',source_sha(data),len(data))
 for offset in range(0,len(enc),700):
  print(label+'-PART',offset//700,enc[offset:offset+700])
