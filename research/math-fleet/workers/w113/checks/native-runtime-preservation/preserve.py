"""Length- and SHA-bound transfer of the original GitHub-hosted native runtime."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import zipfile

here=Path(__file__).resolve().parent
plan=json.loads((here/'archive.json').read_bytes())
repo='repos/tharunekam/math-work'
def api(url):
    return json.loads(subprocess.check_output(['gh','api',repo+url]))
run=api('/actions/runs/'+str(plan['source_run']))
art=api('/actions/artifacts/'+str(plan['artifact']))
assert run['head_sha']==plan['source_head'] and run['head_branch']=='research/math-fleet/w113'
assert (art['id'],art['workflow_run']['id'],art['workflow_run']['head_sha'],art['name'],art['size_in_bytes'],art['digest'],art['expired'])==(
    plan['artifact'],plan['source_run'],plan['source_head'],plan['name'],plan['bytes'],'sha256:'+plan['sha256'],False)
out=Path('native-runtime-preservation')
out.mkdir()
file=out/'15933753073-original.zip'
with file.open('wb') as f:
    subprocess.run(['gh','api',repo+'/actions/artifacts/'+str(plan['artifact'])+'/zip'],stdout=f,check=True)
with file.open('rb') as f: digest=hashlib.file_digest(f,'sha256').hexdigest()
assert file.stat().st_size==plan['bytes'] and digest==plan['sha256']
with zipfile.ZipFile(file) as z:
    assert z.namelist()==['kernel-shared.tar.zst'] and z.testzip() is None
    member=z.getinfo('kernel-shared.tar.zst')
details=dict(plan,registered_at=art['created_at'],native_tgz_bytes=member.file_size,
             trigger=os.environ['GITHUB_SHA'],member_crc32=member.CRC,verified=True)
(out/'preservation.json').write_text(json.dumps(details,sort_keys=True,indent=2)+'\n')
print('ORIGINAL_NATIVE_RUNTIME_PRESERVED',json.dumps(details,sort_keys=True),flush=True)
