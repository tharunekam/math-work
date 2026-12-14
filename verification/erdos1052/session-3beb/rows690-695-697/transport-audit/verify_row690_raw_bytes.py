from pathlib import Path
import json,zipfile,hashlib,base64,stat
P=Path('/workspace/scratch/67c9953d4cb1')
prefix='verification/erdos1052/session-3beb/rows690-695-697/runs/49239669704/row690/'
repo=P/'pr221058-registry-3beb'; raw=P/'audit/row690-results-49239669704'; root=repo/prefix
manifest=json.loads((P/'audit/row690-archive-bindings.json').read_bytes())
assert len(manifest)==306
inventory=json.loads((raw/'artifact-members.json').read_bytes())
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
errors=[]; records=[]; cr=[]; zip_checks=[]
with zipfile.ZipFile(raw/'artifact.zip') as z:
 assert sha((raw/'artifact.zip').read_bytes())=='34f211639387b95a01a21cb57e3cc059b7240c4119954acfce0b6db9d4d6f018'
 assert set(z.namelist())==set(inventory) and len(z.namelist())==330
 for name,item in inventory.items():
  b=z.read(name)
  assert len(b)==item['bytes'] and sha(b)==item['sha256']
 for item in manifest:
  assert item['path'].startswith(prefix)
  rel=item['path'][len(prefix):];p=repo/item['path'];b=p.read_bytes();d={'path':rel,'mode':'100755' if p.stat().st_mode&stat.S_IXUSR else '100644','bytes':len(b),'sha256':sha(b),'git_blob':blob(b)}
  if [d['bytes'],d['sha256'],d['git_blob']]!=[item['bytes'],item['sha256'],item['git_blob_sha1']]:errors.append({'path':rel,'kind':'raw_archive_manifest'})
  if b'\r' in b:cr.append({'path':rel,'CR':b.count(b'\r'),'LF':b.count(b'\n')})
  if rel.startswith('text-evidence/'):
   member='results/'+rel[len('text-evidence/'):];target=z.read(member);origin='ZIP:'+member;zip_checks.append(rel)
  elif rel.startswith('artifact-evidence/'):
   member=rel[len('artifact-evidence/'):];target=z.read(member);origin='ZIP:'+member;zip_checks.append(rel)
  elif rel.startswith('source-review/'):
   target=(P/'audit/rows690-695-697'/rel.split('/',1)[1]).read_bytes();origin='independent-source-review'
  elif rel=='job.log':
   encoded=b''.join((raw/'job-log.base64').read_bytes().split());target=base64.b64decode(encoded,validate=True);assert base64.b64encode(target)==encoded;origin='raw GitHub job-log base64'
  else:
   target=(raw/rel).read_bytes();origin='original local audit metadata'
  if b!=target:errors.append({'path':rel,'kind':'raw_origin_mismatch','origin':origin,'source_bytes':len(target),'source_sha256':sha(target),'source_blob':blob(target)})
  d['raw_origin']=origin;records.append(d)
print(json.dumps({'row':690,'tree':'1a56c375c83459faff9c0087e7d444a8bb48783a','zip_members_verified':330,'zip_backed_remote_files':len(zip_checks),'manifest_file_count':len(manifest),'errors':errors,'files_with_CR':cr,'files':records}))

