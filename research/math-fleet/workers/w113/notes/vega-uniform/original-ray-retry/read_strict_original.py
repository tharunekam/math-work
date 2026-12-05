"""Link the independently owned strict-region readback without downloading its source ZIP again."""
import base64
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

def api(path):
    return json.loads(subprocess.check_output(['gh','api','repos/tharunekam/math-work/'+path]))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    plan=json.loads(Path(__file__).with_name('plan.json').read_bytes())
    original=plan['strict_original_sidecar']
    marker=Path('trigger/research/math-fleet/workers/w113/notes/vega-uniform/original-ray-retry/immutable-request.json')
    control=json.loads(marker.read_bytes())
    producer=api('actions/runs/47567114620')
    assert (producer['head_sha'],producer['head_branch'],producer['path'])==(
        '47059fe03a8369997e2515aa0ff4d3059f12f31e','research/math-fleet/w113',
        '.github/workflows/w113-read-ball-and-strict-originals.yml')
    out=Path('ray-minimum-retry-verdict/strict-original')
    out.mkdir(parents=True,exist_ok=True)
    receipt={'source_run':original['run'],'source_job':original['job'],'source_artifact':original['artifact'],
      'zip_sha256':original['sha256'],'readback_run':producer['id'],'readback_head':producer['head_sha'],
      'observed_status':producer['status'],'observed_conclusion':producer['conclusion']}
    bound=control.get('strict_retention')
    if bound:
        commit=bound['commit']
        assert re.fullmatch('[0-9a-f]{40}',commit)
        folder='research/math-fleet/workers/w113/checks/original-ball-strict/'+str(original['run'])+'/'
        def content(name):
            meta=api('contents/'+folder+name+'?ref='+commit)
            raw=base64.b64decode(meta['content'])
            assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==meta['sha']
            return raw
        raw=content('receipt.json')
        assert sha(raw)==bound['receipt_sha256']
        original_receipt=json.loads(raw)
        src=original_receipt['source']
        assert (src['run'],src['job'],src['head'],src['sha256'],src['artifact'],src['size'])==(
            original['run'],original['job'],original['head'],original['sha256'],original['artifact'],original['bytes'])
        data=content('C00RayAdmissible.log')
        failure=original_receipt['direct']['C00RayAdmissible']['original']
        assert failure['source_sha256']==original['module']['sha256'] and failure['stdout_sha256']==sha(data)
        assert original_receipt['members']['C00RayAdmissible.log']['sha256']==sha(data)
        archive=api('contents/'+folder+str(original['artifact'])+'-original.zip?ref='+commit)
        assert archive['size']==original['bytes'] and archive['sha']==bound['zip_git_blob']
        (out/'C00RayAdmissible.log').write_bytes(data)
        (out/'independent-readback.json').write_bytes(raw)
        receipt.update({'retaining_commit':commit,'zip_git_blob':archive['sha'],'receipt_sha256':sha(raw),'diagnostic_sha256':sha(data)})
        print('STRICT_ORIGINAL_RETAINED',commit,archive['sha'],sha(data),flush=True)
    else:
        print('STRICT_ORIGINAL_SEPARATE_PRODUCER',producer['html_url'],producer['status'],flush=True)
    (out/'source.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')

if __name__=='__main__':
    main()
