"""Read two exact terminal original Lean archives. This job performs no Lean compilation."""
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import zipfile
from pathlib import Path

REPO='repos/tharunekam/math-work/'
BRANCH='research/math-fleet/w113'
WK=Path('research/math-fleet/workers/w113')
ROOT=Path(os.environ['RUNNER_TEMP'])/'original-ball-strict'
TARGET=ROOT/WK/'checks/original-ball-strict'
ALLOWED={'propext','Classical.choice','Quot.sound'}
INPUTS=[
  {
    "tag": "ball",
    "run": 47548175801,
    "head": "24f1f76dd682a6d45218441122462e57680a317d",
    "job": 145761509060,
    "artifact": 15951869163,
    "size": 1061191,
    "sha256": "0ac052cfd7c53da428fc0c5d5be6153af3c63824e8bd58f9089e08c6b2729320",
    "artifact_name": "w113-original-uniform-ball-24f1f76dd682a6d45218441122462e57680a317d",
    "workflow": ".github/workflows/w113-original-uniform-ball.yml",
    "request": "notes/vega-uniform/original-ball-request.json",
    "request_sha256": "c9bdfa5f54bb6b22a9c28ff22420f8cf17f21c8c0da26b6bfc611e2dfe576590",
    "required_logs": [
      "BilinearTransfer",
      "BallRealBounds"
    ],
    "errors": [
      "BilinearTransfer",
      "GraphBilinearTransfer",
      "BallRealBounds",
      "UniformBallWhole",
      "UniformBallRegistered"
    ]
  },
  {
    "tag": "strict",
    "run": 47548283077,
    "head": "7f36b792b8085838ebfe16231a2af46802cb8a72",
    "job": 145761824712,
    "artifact": 15951611399,
    "size": 2118553,
    "sha256": "42002827192f4d1dc18f3e759b31e705df6807908ce1c5ea44999ad1e291f951",
    "artifact_name": "w113-original-cell-sharpness-7f36b792b8085838ebfe16231a2af46802cb8a72",
    "workflow": ".github/workflows/w113-original-cell-sharpness.yml",
    "request": "notes/vega-uniform/registered-ray-request.json",
    "request_sha256": "20e6fb3d0368171a599a14560f2faaa0b87fd20c0664a390b84818e462eecd41",
    "required_logs": [
      "C00BoundaryLower",
      "C00RayAdmissible"
    ],
    "errors": [
      "C00BoundaryLower",
      "C00RayAdmissible",
      "C00RegisteredAdmission",
      "RayUpper",
      "RaySharpness"
    ]
  }
]

def sha(b):return hashlib.sha256(b).hexdigest()
def write(p,d):p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
def api(path,body=None,method='POST'):
    args=['gh','api',REPO+path]
    if body is not None:args.extend(['--method',method,'--input','-'])
    return json.loads(subprocess.check_output(args,input=None if body is None else json.dumps(body).encode()))
def trace(log,names,claims):
    text=log.decode()
    assert set(names)==set(claims) and 'sorryAx' not in text
    for n in names:
        match=re.search(re.escape(n)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text,re.S)
        assert match,n
        axs=sorted(k.strip() for k in (match[1] or '').split(',') if k.strip())
        assert axs==sorted(claims[n]) and set(axs)<=ALLOWED

def inspect(q):
    source=Path(q['tag'])/WK
    dest=TARGET/str(q['run'])
    dest.mkdir(parents=True,exist_ok=True)
    run=api('actions/runs/'+str(q['run']))
    assert (run['head_sha'],run['status'],run['conclusion'],run['run_attempt'],run['head_branch'],run['path'])==(
        q['head'],'completed','failure',1,BRANCH,q['workflow'])
    job=api('actions/jobs/'+str(q['job']))
    assert (job['run_id'],job['head_sha'],job['status'],job['conclusion'])==(run['id'],q['head'],'completed','failure')
    art=api('actions/artifacts/'+str(q['artifact']))
    assert not art['expired'] and art['workflow_run']['id']==run['id'] and art['workflow_run']['head_sha']==q['head']
    assert (art['name'],art['digest'],art['size_in_bytes'])==(q['artifact_name'],'sha256:'+q['sha256'],q['size'])
    raw=subprocess.check_output(['gh','api',REPO+'actions/artifacts/'+str(q['artifact'])+'/zip'])
    assert len(raw)==q['size'] and sha(raw)==q['sha256']
    archive=dest/(str(q['artifact'])+'-original.zip')
    archive.write_bytes(raw)
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=q['tag'],text=True).strip()==q['head']
    spec=(source/q['request']).read_bytes()
    assert sha(spec)==q['request_sha256']
    rows={m['module']:m for m in json.loads(spec)['modules']}
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        inventory={n:{'sha256':sha(z.read(n)),'bytes':len(z.read(n))} for n in z.namelist()}
        runtime=json.loads(z.read('runtime.json'))
        assert runtime['zip']==15926585423 and runtime['sha256']=='a8185a81ed322a4a8caa49a85d3d61da4bcc42261ca11f7107141d2f328b1105'
        assert runtime['bridge_olean']=='096b1d21e5e7c0601d6cfd7fba5edbc6f1dbf21c96bf431143051a6938cde9e5'
        state=json.loads(z.read('modules.json'))
        if q['tag']=='ball': passed,failed=state,json.loads(z.read('diagnostics.json'))
        else: passed,failed=state['accepted'],state['errors']
        assert set(passed)|set(failed)==set(rows) and not set(passed)&set(failed)
        assert set(failed)==set(q['errors'])
        direct,blocked={},{}
        for n,row in rows.items():
            code=(source/row['source']).read_bytes();assert sha(code)==row['sha256']
            if n in passed:
                rec=passed[n];log=z.read(n+'.log')
                assert rec==json.loads(z.read(n+'.json')) and rec['exit']==0
                assert rec['command']==['lean','-j1','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
                assert z.read(n+'.lean')==code and rec['source_sha256']==row['sha256']
                assert inventory[n+'.olean']['sha256']==rec['olean_sha256'] and sha(log)==rec['stdout_sha256']
                trace(log,row['theorems'],rec['axioms'])
            elif n+'.log' in inventory:
                log=z.read(n+'.log')
                name=n+'-failed.json'
                if name in inventory:
                    err=json.loads(z.read(name))
                    assert err['source_sha256']==sha(code) and err['exit']!=0 and sha(log)==err['stdout_sha256']
                else:
                    err={'source_sha256':sha(code),'stdout_sha256':sha(log),'post_compile':failed[n]}
                direct[n]={'original':err,'diagnostic':failed[n]}
                (dest/(n+'.lean')).write_bytes(code)
                (dest/(n+'.log')).write_bytes(log)
                write(dest/(n+'-diagnostic.json'),direct[n])
                print('ORIGINAL_NATIVE_LOG',q['tag'],n,flush=True)
                print(log.decode(),flush=True)
            else:
                block=failed[n]
                parents=block.get('failed_imports',block.get('failed_prerequisites'))
                assert parents and all(p in failed for p in parents),(n,block)
                blocked[n]=parents
        assert all(n in direct for n in q['required_logs'])
        write(dest/'receipt.json',{'source':q,'native_status':'partial','accepted':passed,'direct':direct,
              'blocked':blocked,'members':inventory,'runtime':runtime})
        print('ORIGINAL_AUTHENTICATED',q['tag'],len(passed),list(direct),list(blocked),flush=True)

def publish():
    assert all((TARGET/str(q['run'])/'receipt.json').is_file() for q in INPUTS)
    entries=[]
    for file in sorted(TARGET.rglob('*')):
        if not file.is_file():continue
        data=file.read_bytes()
        blob=api('git/blobs',{'encoding':'base64','content':base64.b64encode(data).decode()})['sha']
        assert blob==hashlib.sha1(b'blob '+str(len(data)).encode()+bytes(1)+data).hexdigest()
        entries.append({'path':file.relative_to(ROOT).as_posix(),'mode':'100644','type':'blob','sha':blob})
    for _ in range(12):
        previous=api('git/ref/heads/'+BRANCH)['object']['sha'];old=api('git/commits/'+previous)['tree']['sha']
        for q in INPUTS:
            folder=(TARGET/str(q['run'])).relative_to(ROOT).as_posix()
            seen=subprocess.run(['gh','api',REPO+'contents/'+folder+'?ref='+previous],capture_output=True)
            if seen.returncode:assert b'404' in seen.stderr,seen.stderr
            else:
                stored={f['path']:f['sha'] for f in json.loads(seen.stdout)}
                assert all(e['path'] not in stored or stored[e['path']]==e['sha'] for e in entries)
        tree=api('git/trees',{'base_tree':old,'tree':entries})['sha']
        if tree==old:print('DUAL_NATIVE_RECEIPTS_COMMIT',previous,flush=True);return
        commit=api('git/commits',{'parents':[previous],'tree':tree,'message':
            'Preserve the actual weighted-ball and strict-ray Lean originals and raw diagnostics'})['sha']
        try:
            api('git/refs/heads/'+BRANCH,{'sha':commit,'force':False},'PATCH')
            print('DUAL_NATIVE_RECEIPTS_COMMIT',commit,flush=True);return
        except subprocess.CalledProcessError:
            if api('git/ref/heads/'+BRANCH)['object']['sha']==previous:raise
            time.sleep(2)
    raise RuntimeError('concurrent W113 updates while publishing')

if __name__=='__main__':
    if sys.argv[1:]==['publish']:publish()
    else:
        for q in INPUTS:inspect(q)
