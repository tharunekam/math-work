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
OUT = ROOT/'strict-final-result'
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


def download(spec):
    run=meta('actions/runs/'+str(spec['run']))
    assert (run['head_sha'],run['head_branch'],run['path'],run['status'],run['run_attempt'])==(
        spec['head'],'research/math-fleet/w113',spec['workflow'],'completed',1)
    art=meta('actions/artifacts/'+str(spec['artifact']))
    assert art['workflow_run']['id']==spec['run'] and art['workflow_run']['head_sha']==spec['head']
    assert (art['name'],art['size_in_bytes'],art['digest'],art['expired'])==(
        spec['name'],spec['bytes'],'sha256:'+spec['sha256'],False)
    b=api('actions/artifacts/'+str(spec['artifact'])+'/zip')
    assert len(b)==spec['bytes'] and sha(b)==spec['sha256']
    return valid_zip(b)

def main():
    OUT.mkdir()
    assert sha(Path(__file__).read_bytes())==PLAN['checker_sha256']
    assert subprocess.check_output(['git','-C',str(ROOT/'proof'),'rev-parse','HEAD'],text=True).strip()==PLAN['proof_commit']
    ev=ROOT/'evidence'/WK;old=ROOT/'old'/WK/'notes/vega-uniform'
    native=mod('native',ev/'notes/vega-deletions/frontier/check_frontier.py')
    it=mod('integrated',ev/'release/final/integrated.py')
    common_file=ROOT/'control'/WK/'checks/native-runtime-preservation/restore_verified_runtime.py'
    assert sha(common_file.read_bytes())==PLAN['runtime_helper_sha256']
    common=mod('c00_verified',common_file)
    rows={r['module']:r for r in PLAN['sources']}
    raw={n:(SRC/r['source']).read_bytes() for n,r in rows.items()}
    for n,r in rows.items():
        assert (sha(raw[n]),gitblob(raw[n]),len(raw[n]))==(r['source_sha256'],r['git_blob'],r['bytes'])
        assert re.findall(r'^#print\s+axioms\s+([\w.]+)\s*$',raw[n].decode(),re.M)==r['theorems']
    native.OUT=OUT
    env=common.restore_verified_runtime(native,it)
    rt=json.loads((OUT/'runtime.json').read_bytes())
    assert (rt['zip'],rt['sha256'],rt['bridge_olean'])==(15933753073,common.C00_SHA,native.BRIDGE)
    cache_file=old/'check_registered_ray.py';cache=mod('cache',cache_file)
    cache.complete_mathlib(env,{k for row in rows.values() for k in row['imports']})
    passed={};errors={}
    strict=download(PLAN['strict_predecessor'])
    state=json.loads(strict.read('modules.json'))
    orig_dir=SRC/'checks/original-ball-strict/47548283077'
    original=(orig_dir/'15951611399-original.zip').read_bytes()
    assert sha(original)=='42002827192f4d1dc18f3e759b31e705df6807908ce1c5ea44999ad1e291f951'
    assert strict.read('15951611399-original.zip')==original
    assert set(state['errors'])=={'C00RayAdmissible','C00RayIndependence'} and len(state['accepted'])==7
    for n in state['accepted']:
        passed[n]=restored(strict,n,raw[n],rows[n]['theorems'],state['accepted'],FORMAL)
    (OUT/'actual-prior-C00RayAdmissible.log').write_bytes(strict.read('C00RayAdmissible.log'))
    strict.close()
    ray=download(PLAN['ray_predecessor'])
    rr=json.loads(ray.read('ray-modules.json'))['accepted']
    for n in ('C00BoundaryLower','RayUpper'):
        passed[n]=restored(ray,n,raw[n],rows[n]['theorems'],rr,FORMAL)
    ray.close()
    for n in ('C00RayAdmissible','C00RayIndependence','C00RegisteredAdmission','RaySharpness'):
        fail=[k for k in rows[n]['imports'] if k in errors]
        if fail:
            errors[n]={'failed_prerequisites':fail}
        else:
            (FORMAL/(n+'.lean')).write_bytes(raw[n]);(OUT/(n+'.lean')).write_bytes(raw[n])
            try:
                row=native.compile_module(env,n,rows[n]['theorems'])
                assert row['source_sha256']==rows[n]['source_sha256']
                passed[n]=row
                shutil.copyfile(FORMAL/(n+'.olean'),OUT/(n+'.olean'))
            except (RuntimeError,ValueError,subprocess.SubprocessError,OSError) as e:
                errors[n]={'diagnostic':repr(e)}
                log=OUT/(n+'.log')
                if log.exists():print('COMPLETE_STRICT_NATIVE_DIAGNOSTIC',n,log.read_text(),flush=True)
        record('modules.json',{'accepted':passed,'errors':errors,'source':PLAN['proof_commit']})
    if 'RaySharpness' in passed:
        assert set(passed)==set(rows) and not errors
        name='VegaC00Sharp.sharp_under_strict_guards'
        result={'verified':True,'theorem':name,'axioms':passed['RaySharpness']['axioms'][name],
                'object_sha256':passed['RaySharpness']['olean_sha256'],'modules':passed,'runtime':rt,
                'original_run':47548283077,'strict_native':PLAN['strict_predecessor'],'ray_native':PLAN['ray_predecessor']}
        record('accepted-repaired-sharpness.json',result)
        print('ORIGINAL_STRICT_RAY_NATIVE',json.dumps(result,sort_keys=True),flush=True)
    if errors: raise RuntimeError(str(errors))
if __name__=='__main__':main()
