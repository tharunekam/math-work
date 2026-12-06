"""Recheck the five strict-ray obligations using their actual native predecessor objects."""
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from zipfile import ZipFile

ROOT = Path(os.environ['GITHUB_WORKSPACE'])
WK = Path('research/math-fleet/workers/w113')
HERE = Path(__file__).resolve().parent
PLAN = json.loads((HERE/'request.json').read_bytes())
SRC = ROOT/'proof'/WK
FORMAL = ROOT/'formal'
OUT = ROOT/'strict-result'
ALLOWED = {'propext','Quot.sound','Classical.choice'}

def sha(b):
    return hashlib.sha256(b).hexdigest()

def gitblob(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()

def api(p):
    return subprocess.check_output(['gh','api','repos/tharunekam/math-work/'+p])

def meta(p):
    return json.loads(api(p))

def record(n,d):
    (OUT/n).write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')

def ensure(b,message):
    if not b: raise ValueError(message)

def mod(n,p):
    sp=importlib.util.spec_from_file_location(n,p)
    item=importlib.util.module_from_spec(sp);sp.loader.exec_module(item)
    return item

def restored(z, name, source, theorems, raw_rows, build):
    row=raw_rows[name]; raw=z.read(name+'.lean'); obj=z.read(name+'.olean'); log=z.read(name+'.log')
    assert row==json.loads(z.read(name+'.json')) and row['exit']==0
    assert row['command']==['lean','-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean']
    assert raw==source and (sha(raw),sha(obj),sha(log))==(row['source_sha256'],row['olean_sha256'],row['stdout_sha256'])
    assert set(row['axioms'])==set(theorems)
    for decl,axioms in row['axioms'].items():
        m=re.search(re.escape(decl)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log.decode(),re.S)
        assert m is not None
        found={v.strip() for v in (m.group(1) or '').split(',') if v.strip()}
        assert set(axioms)==found and found<=ALLOWED
    for suffix in ('.lean','.olean','.olean.private','.olean.server','.ir','.log','.json'):
        key=name+suffix
        if key not in z.namelist(): continue
        (OUT/key).write_bytes(z.read(key))
        if suffix not in ('.log','.json'):
            (build/key).write_bytes(z.read(key))
    return row

def matching_artifact(run,head,prefix):
    a=meta('actions/runs/'+str(run)+'/artifacts?per_page=100')['artifacts']
    cand=[k for k in a if k['name']==prefix+head and not k['expired']]
    assert len(cand)<=1
    if not cand:return None
    item=cand[0]
    assert (item['workflow_run']['id'],item['workflow_run']['head_sha'])==(run,head)
    b=api('actions/artifacts/'+str(item['id'])+'/zip')
    assert len(b)==item['size_in_bytes'] and 'sha256:'+sha(b)==item['digest']
    return b

def valid_zip(raw):
    z=ZipFile(io.BytesIO(raw))
    assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
    return z

def wait():
    donor=PLAN['shared_native']
    deadline=time.monotonic()+300*60
    while True:
        run=meta('actions/runs/'+str(donor['run']))
        assert run['head_sha']==donor['head'] and run['path']==donor['workflow'] and run['run_attempt']==1
        done=run['status']=='completed'
        if done or time.monotonic()>=deadline:break
        time.sleep(100)
    with open(os.environ['GITHUB_OUTPUT'],'a') as f:print('done='+str(done).lower(),file=f)
    print('SHARED_ORIGINAL_TERMINAL',done,flush=True)

def main(stage):
    OUT.mkdir(exist_ok=True)
    old=ROOT/'old'/WK/'notes/vega-uniform'
    reqfile=old/'registered-ray-request.json'
    assert sha(reqfile.read_bytes())==PLAN['old_request_sha256']
    req=json.loads(reqfile.read_bytes())
    assert sha((old/'registered-ray-source-bindings.json').read_bytes())==req['source_registry_sha256']
    assert subprocess.check_output(['git','-C',str(ROOT/'proof'),'rev-parse','HEAD'],text=True).strip()==PLAN['proof_commit']
    assert sha(Path(__file__).read_bytes())==PLAN['checker_sha256']
    rows={r['module']:r for r in PLAN['sources']}
    original={r['module']:r for r in req['modules']}
    assert set(original)==set(rows)-{'C00RayIndependence'} and len(original)==12
    assert {n for n in original if rows[n]['source_sha256']!=original[n]['sha256']}=={'C00BoundaryLower','C00RayAdmissible'}
    assert req['independent_mass']['sha256']==rows['C00RayIndependence']['source_sha256']
    sources={}; imports=set()
    for n,row in rows.items():
        data=(SRC/row['source']).read_bytes()
        assert (len(data),sha(data),gitblob(data))==(row['bytes'],row['source_sha256'],row['git_blob'])
        assert re.findall(r'^#print\s+axioms\s+([\w.]+)\s*$',data.decode(),re.M)==row['theorems']
        checked_imports=re.findall(r'^import\s+([\w.]+)\s*$',data.decode(),re.M)
        assert checked_imports==row['imports']
        imports.update(checked_imports);sources[n]=data
    ev=ROOT/'evidence'/WK
    native=mod('native',ev/'notes/vega-deletions/frontier/check_frontier.py')
    it=mod('integrated',ev/'release/final/integrated.py');cache=mod('mathlib_original',old/'check_registered_ray.py')
    assert sha(Path(native.__file__).read_bytes())==PLAN['native_sha256']
    assert sha(Path(it.__file__).read_bytes())=='125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    native.OUT=OUT;env=native.restore_runtime(it)
    runtime=json.loads((OUT/'runtime.json').read_bytes())
    assert (runtime['zip'],runtime['sha256'],runtime['bridge_olean'])==(req['original_runtime']['artifact_id'],req['original_runtime']['zip_sha256'],req['registered_object_sha256'])
    assert sha((FORMAL/'H1Bridge.lean').read_bytes())==req['registered_source_sha256']
    assert req['original_runtime']['lean_revision'] in runtime['runtime']['lean']
    cache.complete_mathlib(env,imports)
    if stage=='independent':
        archived=Path(os.environ['RUNNER_TEMP'])/'w113-sealed-recovery/strict-ball/15951611399-original.zip'
        raw=archived.read_bytes()
    else:
        raw=(ROOT/'previous'/'15951611399-original.zip').read_bytes()
    assert len(raw)==2118553 and sha(raw)==PLAN['original_zip_sha256']
    (OUT/'15951611399-original.zip').write_bytes(raw)
    passed={};errors={}
    z=valid_zip(raw)
    state=json.loads(z.read('modules.json'))
    assert len(state['accepted'])==7 and set(state['errors'])==set(PLAN['original_failures'])
    for n in state['accepted']:
        passed[n]=restored(z,n,sources[n],rows[n]['theorems'],state['accepted'],FORMAL)
    z.close()
    def compile_one(n):
        missing=[k for k in rows[n]['imports'] if k in errors]
        if missing: errors[n]={'failed_prerequisites':missing};return
        (FORMAL/(n+'.lean')).write_bytes(sources[n]);(OUT/(n+'.lean')).write_bytes(sources[n])
        try:
            entry=native.compile_module(env,n,rows[n]['theorems'])
            assert entry['source_sha256']==rows[n]['source_sha256']
            passed[n]=entry;shutil.copyfile(FORMAL/(n+'.olean'),OUT/(n+'.olean'))
        except (RuntimeError,ValueError,subprocess.SubprocessError,OSError) as e:
            errors[n]={'diagnostic':repr(e)}
            print('ORIGINAL_STRICT_NATIVE_DIAGNOSTIC',n,flush=True)
            if (OUT/(n+'.log')).exists():print((OUT/(n+'.log')).read_text(),flush=True)
    if stage=='independent':
        compile_one('C00RayAdmissible');compile_one('C00RayIndependence')
    else:
        prev=ROOT/'previous'
        class ArtifactFiles:
            def read(self,p):return (prev/p).read_bytes()
            def namelist(self):return [f.name for f in prev.iterdir()]
        independent=json.loads((prev/'modules.json').read_bytes())
        assert not independent['errors']
        for n in ('C00RayAdmissible','C00RayIndependence'):
            passed[n]=restored(ArtifactFiles(),n,sources[n],rows[n]['theorems'],independent['accepted'],FORMAL)
        shared=PLAN['shared_native']; state=meta('actions/runs/'+str(shared['run']))
        assert (state['head_sha'],state['status'],state['path'])==(shared['head'],'completed',shared['workflow'])
        raw=matching_artifact(shared['run'],shared['head'],shared['artifact_prefix'])
        donor=valid_zip(raw) if raw else None
        prior=json.loads(donor.read('modules.json')) if donor and 'modules.json' in donor.namelist() else {'accepted':{},'errors':{}}
        for n in ('C00BoundaryLower','RayUpper'):
            if n in prior['accepted']:
                passed[n]=restored(donor,n,sources[n],rows[n]['theorems'],prior['accepted'],FORMAL)
            elif n in prior['errors']:
                errors[n]={'authenticated_shared_failure':prior['errors'][n],'run':shared['run']}
                if n+'.log' in donor.namelist():(OUT/(n+'.log')).write_bytes(donor.read(n+'.log'))
            else:
                compile_one(n)
        if donor:donor.close()
        compile_one('C00RegisteredAdmission');compile_one('RaySharpness')
    record('modules.json',{'accepted':passed,'errors':errors,'stage':stage,'original_run':47548283077,'proof_commit':PLAN['proof_commit']})
    assert not errors,errors
    if stage=='final':
        assert set(passed)==set(rows)
        rec={'native_exit':0,'theorem':req['result'],'axioms':passed['RaySharpness']['axioms'][req['result']],
             'original_12_modules':len(original),'exact_independent_mass':passed['C00RayIndependence'],
             'registered_graph':req['registered_object_sha256'],'source_proof':PLAN['proof_commit'],
             'original_7_reused':sorted(state_name for state_name in original if state_name not in PLAN['original_failures']),
             'shared_native':PLAN['shared_native'],'modules':passed}
        record('accepted-sharp-ray.json',rec)
        print('STRICT_ORIGINAL_NATIVE_PASS',req['result'],passed['RaySharpness']['olean_sha256'],flush=True)

if __name__=='__main__':
    if sys.argv[1]=='wait':wait()
    else:main(sys.argv[1])
