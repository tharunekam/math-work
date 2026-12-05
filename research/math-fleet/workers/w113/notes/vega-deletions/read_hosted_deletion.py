from pathlib import Path
import hashlib,io,json,urllib.request,zipfile
base=Path(__file__).resolve().parent
url='https://nightly.link/tharunekam/math-work/actions/artifacts/15938766936.zip'
data=urllib.request.urlopen(url,timeout=45).read()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert len(data)==143488 and sha(data)=='16880820e99561dcca486a51dd8e17fa500799950267768dda2cc16e4f1a27eb'
local=json.loads((base/'native-deletion-minimum.json').read_bytes())
with zipfile.ZipFile(io.BytesIO(data)) as z:
 assert z.testzip() is None
 r=json.loads(z.read('native-deletion-minimum.json'));assert r==local
 hashes={p:sha(z.read(p)) for p in z.namelist() if not p.endswith('/')}
 assert hashes['ColumnDeletionMinimum.lean']==r['source_sha256'] and hashes['ColumnDeletionMinimum.olean']==r['object_sha256']
 assert hashes['native-deletion-minimum.log']==r['stdout_sha256']
 assert sorted(r['theorem_axioms'])==sorted(['two_untouched','no_three_after_few_core_deletions','minimum_core_deletions_for_three_colors'])
 for t,ax in r['theorem_axioms'].items():assert ax==['propext','Classical.choice','Quot.sound'] and t.encode() in z.read('native-deletion-minimum.log')
 assert r['exit_code']==0
 m={'run_id':47525550185,'run_head':'29f0aecd219ae55331361be49790c34f92f86724','job_id':145691188918,'artifact_id':15938766936,'archive_sha256':sha(data),'archive_bytes':len(data),'started':'2026-12-05T15:08:52Z','completed':'2026-12-05T15:09:14Z','local_receipt_commit':'329fa251ff00498eefda265bcae6cd961f36f908','all_native_receipt_fields_equal':True,'members':hashes,'native':r}
(base/'hosted-deletion-15938766936.zip').write_bytes(data)
(base/'hosted-deletion-15938766936.json').write_text(json.dumps(m,indent=2)+'\n')
print(json.dumps({'source':r['source_sha256'],'object':r['object_sha256'],'members':hashes,'count':len(r['theorem_axioms'])}))
