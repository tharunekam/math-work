"""Recover the actual 21 ray modules and 25 tube modules and check only their pending real joins."""
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from zipfile import ZipFile

ROOT=Path(os.environ['GITHUB_WORKSPACE'])
WK=Path('research/math-fleet/workers/w113')
NOTES=Path('notes/vega-uniform')
HERE=Path(__file__).resolve().parent
P=json.loads((HERE/'request.json').read_bytes())
F=ROOT/'formal'
OUT=ROOT/'ray-final-verdict'

def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path):return json.loads(path.read_bytes())
def j(z,n):return json.loads(z.read(n))
def mod(n,p):
    spec=importlib.util.spec_from_file_location(n,p)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    return m
def record(name,value):
    (OUT/name).write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')
def api(p):return subprocess.check_output(['gh','api','repos/tharunekam/math-work/'+p])

def basis():
    b=P['previous']
    run=json.loads(api('actions/runs/'+str(b['run'])))
    assert (run['head_sha'],run['status'],run['conclusion'],run['run_attempt'])==(b['head'],'completed','failure',1)
    a=json.loads(api('actions/artifacts/'+str(b['artifact'])))
    assert a['workflow_run']['id']==b['run'] and a['workflow_run']['head_sha']==b['head'] and a['name']==b['name']
    assert a['digest']=='sha256:'+b['sha256'] and a['size_in_bytes']==b['bytes'] and not a['expired']
    data=api('actions/artifacts/'+str(b['artifact'])+'/zip')
    assert sha(data)==b['sha256'] and len(data)==b['bytes']
    z=ZipFile(io.BytesIO(data))
    assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
    assert {n for n in j(z,'modules.json')['errors']}=={'RayUpper','RayOriginalMinimum'}
    print('ORIGINAL_RAYUPPER_NATIVE_DIAGNOSTICS',flush=True)
    print(z.read('RayUpper.log').decode(),flush=True)
    (OUT/'previous-RayUpper.log').write_bytes(z.read('RayUpper.log'))
    (OUT/'previous-RayUpper-failed.json').write_bytes(z.read('RayUpper-failed.json'))
    return z

def main():
    OUT.mkdir()
    assert sha(Path(__file__).read_bytes())==P['checker_sha256']
    z=basis()
    ev=ROOT/'evidence'/WK
    native=mod('native',ev/'notes/vega-deletions/frontier/check_frontier.py')
    it=mod('integrated',ev/'release/final/integrated.py')
    layer=ROOT/'prior'/WK/NOTES/'original-ray-retry'
    reuse=mod('certified_originals',layer/'restore_originals.py')
    assert sha((layer/'plan.json').read_bytes())==P['old_plan_sha256']
    plan=read(layer/'plan.json')
    assert sha((layer/'restore_originals.py').read_bytes())==plan['restore_sha256']
    old=ROOT/'original'/WK/NOTES
    req=read(old/'original-minimum-request.json')
    assert sha((old/'original-minimum-request.json').read_bytes())==plan['original_request_sha256']
    reg=j(z,'repaired-source-registry.json')
    source=ROOT/'proof'/WK
    assert subprocess.check_output(['git','-C',str(ROOT/'proof'),'rev-parse','HEAD'],text=True).strip()==P['source_commit']
    assert set(P['changed'])=={'RayUpper','RayOriginalMinimum'}
    rows={r['module']:dict(r) for r in reg['modules']}
    checked={}
    for n,row in rows.items():
        if n in P['changed']:
            new=P['changed'][n]
            assert row['sha256']==new['previous_sha256'] and new['source']==row['source']
            row['sha256']=new['sha256']
        blob=(source/row['source']).read_bytes()
        assert sha(blob)==row['sha256']
        assert re.findall(r'^#print\s+axioms\s+([\w.]+)\s*$',blob.decode(),re.M)==row['theorems']
        checked[n]=blob
    for name,key in (('RayUniqueMinimum','global_minimum_corollary'),('RayExplicitMinimum','explicit_witness')):
        row=req[key];raw=(source/row['source']).read_bytes()
        assert sha(raw)==row['sha256']
        checked[name]=raw
    native.OUT=OUT
    runtime_file=ROOT/'control'/WK/'checks/native-runtime-preservation/restore_verified_runtime.py'
    assert sha(runtime_file.read_bytes())=='ada8b001dcb0a9ec00e4f39b109b3f9818fc7506b121ee7da47334d5b6ad87de'
    runtime=mod('c00_verified_runtime',runtime_file)
    env=runtime.restore_verified_runtime(native,it)
    rt=read(OUT/'runtime.json')
    assert (rt['zip'],rt['sha256'])==(15933753073,'d2bb5834413013e29001e69429c475f711c2324305cb26e04ce55ed968d21b11')
    assert rt['bridge_olean']==reg['registered_object_sha256'] and rt['runtime']['formal']==it.FORMAL_REV and rt['runtime']['mathlib']==it.MATHLIB
    assert sha((F/'H1Bridge.lean').read_bytes())==reg['registered_source_sha256']
    packed=z.read(str(plan['source_archive']['id'])+'-original.zip')
    original=OUT/'prior-481-native.zip';original.write_bytes(packed)
    passed,explicit,dynamic=reuse.recover(original,plan,req,F,OUT)
    original.unlink()
    previous=j(z,'modules.json')['accepted']
    assert len(previous)==21 and len(rows)==23
    for n in previous:
        if n in passed: assert passed[n]==previous[n];continue
        passed[n]=reuse.registered(z,n,rows[n],previous[n],F,OUT)
    assert all((F/(n+'.lean')).read_bytes()==checked[n] for n in passed)
    assert set(passed)==set(rows)-set(P['changed'])
    assert dynamic['distinct_policies']==53248
    tubert=plan['original_tube_sidecar']
    candidates=[n for n in z.namelist() if n.split('/')[-1]==str(tubert['artifact'])+'-original.zip']
    assert len(candidates)==1
    raw=z.read(candidates[0]);assert len(raw)==tubert['bytes'] and sha(raw)==tubert['sha256']
    tube=ZipFile(io.BytesIO(raw));assert tube.testzip() is None and len(tube.namelist())==len(set(tube.namelist()))
    tbl=j(tube,'modules.json');assert len(tbl['accepted'])==25 and set(tbl['errors'])=={'TubeEveryCycle'}
    trow=P['tube'];tube_source=(source/trow['source']).read_bytes();assert sha(tube_source)==trow['sha256']
    paths={i for row in rows.values() for i in row['imports']}
    for n in tbl['accepted']:
        paths.update(re.findall(r'^import\s+([\w.]+)\s*$',tube.read(n+'.lean').decode(),re.M))
    cache=mod('old_cache',old/'check_registered_ray.py')
    cache.complete_mathlib(env,paths)
    errors={};newly={}
    def compile_module(n,raw,names):
        (F/(n+'.lean')).write_bytes(raw);(OUT/(n+'.lean')).write_bytes(raw)
        try:
            info=native.compile_module(env,n,names)
            assert info['source_sha256']==sha(raw)
            shutil.copyfile(F/(n+'.olean'),OUT/(n+'.olean'))
            return info
        except (RuntimeError,OSError,ValueError,subprocess.SubprocessError) as exc:
            errors[n]={'native_diagnostic':repr(exc)}
            print('FULL_RETURNED_NATIVE_LOG',n,flush=True)
            p=OUT/(n+'.log')
            if p.exists():print(p.read_text(),flush=True)
            return None
    for n in ('RayUpper','RayOriginalMinimum','RayUniqueMinimum'):
        required={'RayUpper':None,'RayOriginalMinimum':'RayUpper','RayUniqueMinimum':'RayOriginalMinimum'}[n]
        if required in errors:errors[n]={'failed_prerequisite':required};continue
        thms=rows[n]['theorems'] if n in rows else req['global_minimum_corollary']['theorems']
        val=compile_module(n,checked[n],thms)
        if val:newly[n]=val
        record('ray-modules.json',{'accepted':dict(passed,**newly),'errors':errors,'policy_roots':dynamic['root_objects'],'distinct_policies':53248})
    if 'RayOriginalMinimum' in newly:
        record('accepted-exact-original-minimum.json',{'theorem':req['result'],'native':newly['RayOriginalMinimum'],'distinct_policies':53248})
    if 'RayUniqueMinimum' in newly:
        record('accepted-global-minimum.json',{'parameter':'26/41','attained_cost':'1/82','native':newly['RayUniqueMinimum']})
    tubeOut=OUT/'tube';tubeOut.mkdir();native.OUT=tubeOut
    for name,val in tbl['accepted'].items():
        row={'sha256':val['source_sha256'],'theorems':list(val['axioms'])}
        reuse.registered(tube,name,row,val,F,tubeOut)
        for ext in ('.olean.private','.olean.server','.ir'):
            if name+ext in tube.namelist():(F/(name+ext)).write_bytes(tube.read(name+ext))
    # Use the authenticated runtime's original working directory and compiler,
    # exactly as the 21 accepted ray modules; no local lean-toolchain file is needed.
    (F/'TubeEveryCycle.lean').write_bytes(tube_source)
    try:
        val=native.compile_module(env,'TubeEveryCycle',trow['theorems'])
        assert val['source_sha256']==trow['sha256']
        shutil.copyfile(F/'TubeEveryCycle.olean',tubeOut/'TubeEveryCycle.olean')
        record('accepted-whole-tube.json',{'native':val,'reused_sources':25,'source_commit':P['source_commit']})
    except (RuntimeError,OSError,ValueError,subprocess.SubprocessError) as exc:
        errors['TubeEveryCycle']={'native_diagnostic':repr(exc)}
        if (tubeOut/'TubeEveryCycle.log').exists():print((tubeOut/'TubeEveryCycle.log').read_text(),flush=True)
    record('all-results.json',{'errors':errors,'new_ray_modules':newly,'ray_reused':sorted(passed),'tube_reused':25})
    print('AUTHENTIC_TARGETED_OUTCOMES',json.dumps({k:v['olean_sha256'] for k,v in newly.items()}),sorted(errors),flush=True)
    if errors:raise RuntimeError(str(errors))
if __name__=='__main__':main()
