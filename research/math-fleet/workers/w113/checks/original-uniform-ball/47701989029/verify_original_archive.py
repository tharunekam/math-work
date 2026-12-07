from pathlib import Path
import hashlib,zipfile,json,re,sys,io
p=Path(__file__).resolve().parent
manifest=json.loads((p/'archive.parts.json').read_text())
pieces=[]
for part in manifest['parts']:
 raw=(p/part['path']).read_bytes()
 assert len(raw)==part['bytes'] and hashlib.sha256(raw).hexdigest()==part['sha256']
 assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==part['git_blob']
 pieces.append(raw)
zraw=b''.join(pieces); H=lambda b:hashlib.sha256(b).hexdigest()
assert len(zraw)==9561901 and H(zraw)=='f5745fdc2c9608d3e5f0c84e5b6772247548421b940a2ea91ddda152e58e07cb'
z=zipfile.ZipFile(io.BytesIO(zraw)); req=json.loads((p/"original-request.json").read_text()); blobs=dict(json.loads((p/"source-git-blobs.json").read_text())); allm=json.loads(z.read('modules.json'))
new={'UniformBallWhole','UniformBallRegistered','SingleTransferReal'}; asm={}
for m in req['modules']:
 n=m['module']; row=json.loads(z.read(n+'.json')); assert row==allm[n] and row['exit']==0
 data={ext:z.read(n+'.'+ext) for ext in ['lean','olean','log']}
 assert H(data['lean'])==m['sha256']==row['source_sha256']
 assert hashlib.sha1(b'blob '+str(len(data['lean'])).encode()+b'\0'+data['lean']).hexdigest()==blobs[n]
 assert H(data['olean'])==row['olean_sha256'] and H(data['log'])==row['stdout_sha256']
 assert row['command']==['lean','-j1','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
 assert set(row['axioms'])==set(m['theorems'])
 for t,a in row['axioms'].items():
  assert set(a)<={'propext','Classical.choice','Quot.sound'}
  log=data['log'].decode()
  match=re.search("'"+re.escape(t)+"' depends on axioms: \\[([^\\]]*)\\]",log)
  assert (match and set(x.strip() for x in match.group(1).split(','))==set(a)) or (not a and t in log), (n,t,a)
 asm[n]=dict(**row,git_source_blob=blobs[n],source_path=m['source'],fresh=n in new,
             object_bytes=len(data['olean']),source_bytes=len(data['lean']),log_bytes=len(data['log']))
orig=json.loads(z.read('accepted-original.json')); el=json.loads(z.read('accepted-elementary.json'))
head='ebadd2d89693b923c639490a1135f1e4a45fc732'
assert orig['worker_commit']==el['worker_commit']==head and orig['native_exit']==el['native_exit']==0 and orig['source_bound']
assert [orig[x] for x in ['radius','inner_radius','inner_unordered_bound']]==['2/25','1/13','1/52']
assert el['module']==allm['SingleTransferReal']
previous=req['native_inputs'][0]; old=z.read('47665202851-original.zip'); assert H(old)==previous['sha256'] and len(old)==previous['bytes']
oz=zipfile.ZipFile(io.BytesIO(old)); reuse=set(previous['reuse']); assert set(asm)-new==reuse
for n in reuse:
 for suffix in ['.lean','.olean','.log','.json']:
  assert z.read(n+suffix)==oz.read(n+suffix),(n,suffix)
data=dict(head=head,run=47701989029,job=146247881302,attempt=1,native_exit=0,artifact=16019917420,
 archive_bytes=len(zraw),archive_sha256=H(zraw),root=orig['theorem'],source_bound=orig['source_bound'],
 inner_radius=orig['inner_radius'],outer_radius=orig['radius'],inner_unordered_bound=orig['inner_unordered_bound'],
 transfer_unordered_bound='3/169',transfer_tube_radius='38/4225',formal=orig['formal'],mathlib=orig['mathlib'],
 runtime=json.loads(z.read('runtime.json')),source_and_objects=asm,reused_original_archive=previous)
assert H(z.read('UniformBallRegistered.olean'))=='1d769f2e368ab3db5c0e038c5884068744bd6af40337c6b2a9f3ca3727f8fa45'
print(json.dumps(data,indent=2,sort_keys=True))
