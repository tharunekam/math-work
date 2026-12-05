"""Retain the last original 66-tube error and its already accepted native prerequisites."""
from pathlib import Path
from zipfile import ZipFile
import base64
import hashlib
import json
import os
import re
import subprocess
import time

REPO='repos/tharunekam/math-work/'
BRANCH='research/math-fleet/w113'
PATH='research/math-fleet/workers/w113/notes/vega-uniform/'
DEST=Path('ray-minimum-retry-verdict/tube-original')
REMOTE='research/math-fleet/workers/w113/checks/original-cycle-tubes/47553974196/'
TARGET='TubeEveryCycle'
PERMITTED={'propext','Quot.sound','Classical.choice'}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def api(path,body=None,method='POST'):
    cmd=['gh','api',REPO+path]
    if body is not None:
        cmd.extend(['--method',method,'--input','-'])
    return json.loads(subprocess.check_output(cmd,input=None if body is None else json.dumps(body).encode()))

def get_text(path,revision):
    blob=api('contents/'+path+'?ref='+revision)
    raw=base64.b64decode(blob['content'])
    assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==blob['sha']
    return raw

def dump(name,obj):
    (DEST/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')

def verify_trace(log,expected):
    content=log.decode()
    assert 'sorryAx' not in content
    for name,axioms in expected.items():
        pattern=re.escape(name)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        m=re.search(pattern,content,re.S)
        assert m,name
        seen={v.strip() for v in (m[1] or '').split(',') if v.strip()}
        assert seen==set(axioms) and seen<=PERMITTED

def save_files():
    nodes=[]
    for f in sorted(DEST.iterdir()):
        raw=f.read_bytes()
        entry={'path':REMOTE+f.name,'mode':'100644','type':'blob'}
        if f.suffix=='.zip':
            blob=api('git/blobs',{'encoding':'base64','content':base64.b64encode(raw).decode()})['sha']
            assert blob==hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
            entry['sha']=blob
        else:
            entry['content']=raw.decode()
        nodes.append(entry)
    for attempt in range(8):
        parent=api('git/ref/heads/'+BRANCH)['object']['sha']
        old=api('git/commits/'+parent)['tree']['sha']
        tree=api('git/trees',{'base_tree':old,'tree':nodes})['sha']
        if tree==old:return parent
        new=api('git/commits',{'parents':[parent],'tree':tree,'message':
            'Preserve the 25 original tube theorem objects and the final profile-wrapper diagnostic'})['sha']
        try:
            api('git/refs/heads/'+BRANCH,{'sha':new,'force':False},'PATCH')
            return new
        except subprocess.CalledProcessError:
            if api('git/ref/heads/'+BRANCH)['object']['sha']==parent:raise
            time.sleep(1)
    raise RuntimeError('concurrent changes prevented original tube readback registration')

def main():
    ref=json.loads(Path(__file__).with_name('plan.json').read_bytes())['original_tube_sidecar']
    marker=Path('trigger/research/math-fleet/workers/w113/notes/vega-uniform/original-ray-retry/immutable-request.json')
    already=json.loads(marker.read_bytes()).get('tube_retention')
    if already:
        commit=already['commit']
        assert re.fullmatch('[a-f0-9]{40}',commit)
        saved=get_text(REMOTE+'original-artifact.json',commit)
        assert sha(saved)==already['receipt_sha256']
        receipt=json.loads(saved)
        assert (receipt['run'],receipt['job'],receipt['source_artifact'],receipt['zip_sha256'])==(
            ref['run'],ref['job'],ref['artifact'],ref['sha256'])
        assert receipt['accepted_modules']==25 and receipt['final_module']==TARGET
        artifact=api('contents/'+REMOTE+str(ref['artifact'])+'-original.zip?ref='+commit)
        assert artifact['size']==ref['bytes'] and artifact['sha']==already['zip_git_blob']
        log=get_text(REMOTE+TARGET+'.log',commit)
        assert sha(log)==receipt['members'][TARGET+'.log']['sha256']
        DEST.mkdir(parents=True,exist_ok=True)
        (DEST/(TARGET+'.log')).write_bytes(log)
        (DEST/'original-artifact.json').write_bytes(saved)
        print('ORIGINAL_TUBE_FINAL_RETENTION',commit,REMOTE,flush=True)
        print(log.decode(),flush=True)
        return
    run=api('actions/runs/'+str(ref['run']))
    meta=api('actions/artifacts/'+str(ref['artifact']))
    assert (run['head_sha'],run['status'],run['conclusion'],run['head_branch'],run['run_attempt'])==(
        ref['head'],'completed','failure',BRANCH,1)
    assert meta['workflow_run']['id']==ref['run'] and meta['workflow_run']['head_sha']==ref['head'] and not meta['expired']
    assert (meta['name'],meta['digest'],meta['size_in_bytes'])==(
        'w113-original-cycle-tubes-'+ref['head'],'sha256:'+ref['sha256'],ref['bytes'])
    raw=subprocess.check_output(['gh','api',REPO+'actions/artifacts/'+str(ref['artifact'])+'/zip'])
    assert (len(raw),sha(raw))==(ref['bytes'],ref['sha256'])
    DEST.mkdir(parents=True,exist_ok=True)
    name=str(ref['artifact'])+'-original.zip'
    (DEST/name).write_bytes(raw)
    request_raw=get_text(PATH+'cycle-tube-request.json',ref['head'])
    assert sha(request_raw)==ref['request_sha256']
    request=json.loads(request_raw)
    registry=get_text(PATH+'cycle-tube-source-bindings.json',ref['head'])
    assert sha(registry)==request['source_registry_sha256']
    entries={m['module']:m for m in request['modules']}
    with ZipFile(DEST/name) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        modules=json.loads(z.read('modules.json'))
        passed,errors=modules['accepted'],modules['errors']
        assert len(entries)==26 and len(passed)==25 and set(errors)=={TARGET} and set(entries)==set(passed)|set(errors)
        log=z.read(TARGET+'.log')
        assert 'failed_prerequisites' not in errors[TARGET] and 'failed_imports' not in errors[TARGET]
        source=get_text('research/math-fleet/workers/w113/'+entries[TARGET]['source'],ref['head'])
        assert sha(source)==ref['module_sha256']==entries[TARGET]['sha256']
        if TARGET+'-failed.json' in z.namelist():
            failure=json.loads(z.read(TARGET+'-failed.json'))
            assert failure['exit']!=0 and failure['source_sha256']==sha(source) and failure['stdout_sha256']==sha(log)
        else:
            failure={'source_sha256':sha(source),'stdout_sha256':sha(log),'post_compile':errors[TARGET]}
        (DEST/(TARGET+'.lean')).write_bytes(source)
        (DEST/(TARGET+'.log')).write_bytes(log)
        dump(TARGET+'-diagnostic.json',failure)
        print('ORIGINAL_TUBE_FINAL_SOURCE_DIAGNOSTIC',flush=True)
        print(log.decode(),flush=True)
        for n,row in passed.items():
            assert row==json.loads(z.read(n+'.json')) and row['exit']==0
            assert row['source_sha256']==sha(z.read(n+'.lean'))==entries[n]['sha256']
            assert row['olean_sha256']==sha(z.read(n+'.olean'))
            assert row['stdout_sha256']==sha(z.read(n+'.log'))
            assert row['command']==['lean','-j1','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
            assert set(row['axioms'])==set(entries[n]['theorems'])
            verify_trace(z.read(n+'.log'),row['axioms'])
        assert 'VegaCycleTubes.all_original_tubes' in passed['TubeOriginal']['axioms']
        arithmetic=json.loads(z.read('original-arithmetic-replay.json'))
        packet=next(x for x in request['data'] if x['source'].endswith('/tube-witnesses.json'))
        assert arithmetic['certify_tube_intervals.mjs']==sha(z.read('tube-witnesses.json.replayed'))==packet['sha256']
        runtime=json.loads(z.read('runtime.json'));rt=request['original_runtime']
        assert (runtime['zip'],runtime['sha256'],runtime['bridge_olean'])==(
            rt['artifact_id'],rt['zip_sha256'],request['registered_object_sha256'])
        assert rt['lean_revision'] in runtime['runtime']['lean']
        dump('original-modules.json',modules)
        dump('original-artifact.json',{'run':ref['run'],'attempt':1,'job':ref['job'],'head':ref['head'],
              'source_artifact':ref['artifact'],'zip_bytes':len(raw),'zip_sha256':sha(raw),
              'source_conclusion':'failure','accepted_modules':len(passed),'final_module':TARGET,'source_registry_sha256':sha(registry),
              'original_arithmetic':arithmetic,'original_runtime':runtime,'preserved_olean_sources':sorted(passed),
              'members':{n:{'bytes':len(z.read(n)),'sha256':sha(z.read(n))} for n in z.namelist()}})
    commit=save_files()
    print('ORIGINAL_TUBE_FINAL_RETENTION',commit,REMOTE,flush=True)

if __name__=='__main__':
    main()
