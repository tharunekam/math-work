"""Read the original strict-region diagnostic without invoking the Lean compiler."""
import base64
import hashlib
import json
import re
import subprocess
from pathlib import Path
from zipfile import ZipFile

def api(path):
    return json.loads(subprocess.check_output(['gh','api','repos/tharunekam/math-work/'+path]))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    plan=json.loads(Path(__file__).with_name('plan.json').read_bytes())
    original=plan['strict_original_sidecar']
    run=api('actions/runs/'+str(original['run']))
    art=api('actions/artifacts/'+str(original['artifact']))
    assert (run['status'],run['conclusion'],run['head_sha'],run['head_branch'])==(
        'completed','failure',original['head'],'research/math-fleet/w113')
    assert not art['expired'] and art['workflow_run']['id']==original['run']
    assert (art['name'],art['digest'],art['size_in_bytes'])==(original['name'],'sha256:'+original['sha256'],original['bytes'])
    raw=subprocess.check_output(['gh','api','repos/tharunekam/math-work/actions/artifacts/'+str(art['id'])+'/zip'])
    assert len(raw)==original['bytes'] and sha(raw)==original['sha256']
    out=Path('ray-minimum-retry-verdict/strict-original')
    out.mkdir(parents=True,exist_ok=True)
    zipname=out/(str(art['id'])+'-original.zip')
    zipname.write_bytes(raw)
    with ZipFile(zipname) as z:
        assert z.testzip() is None
        for item in ('modules.json','C00RayAdmissible.log','C00RayAdmissible-failed.json'):
            (out/item).write_bytes(z.read(item))
        modules=json.loads(z.read('modules.json'));entry=json.loads(z.read('C00RayAdmissible-failed.json'))
        assert 'C00RayAdmissible' in modules['errors'] and 'failed_prerequisites' not in modules['errors']['C00RayAdmissible']
        assert entry['exit']!=0 and entry['source_sha256']==original['module']['sha256']
        assert entry['stdout_sha256']==sha(z.read('C00RayAdmissible.log'))
        print('STRICT_ORIGINAL_COMPILER_LOG\n'+z.read('C00RayAdmissible.log').decode(),flush=True)
        indexed={n:sha(z.read(n)) for n in z.namelist() if n.endswith(('.log','.json'))}
    source=api('contents/research/math-fleet/workers/w113/'+original['module']['source']+'?ref='+original['head'])
    exact=base64.b64decode(source['content'])
    assert sha(exact)==original['module']['sha256']
    (out/'C00RayAdmissible.lean').write_bytes(exact)
    (out/'compiler-original-readback.json').write_text(json.dumps(
      {'run':original['run'],'job':original['job'],'head':original['head'],'zip':original['artifact'],
       'zip_sha256':original['sha256'],'registered_source':original['module'],'original_failure':entry,
       'original_member_digests':indexed},indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    main()
