"""Compile the single corrected quantified tube wrapper against its 25 original objects."""
from pathlib import Path
from zipfile import ZipFile
import base64
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys

from read_tube_original import api, sha, verify_trace

ROOT=Path(os.environ['GITHUB_WORKSPACE'])
FORMAL=ROOT/'formal'
DEST=ROOT/'ray-minimum-retry-verdict'
RESULT=DEST/'tube-wrapper'
WK=Path('research/math-fleet/workers/w113')
TARGET='TubeEveryCycle'
MODULE=Path('notes/vega-uniform/cycle-envelope/tubes/TubeEveryCycle.lean')
PATHS=['VegaCycleTubes.directionalCost_profile','VegaCycleTubes.every_induced_pentagon_tube']
ALLOWED={'propext','Quot.sound','Classical.choice'}

def read(p):
    return json.loads(p.read_bytes())

def record(name,value):
    (RESULT/name).write_text(json.dumps(value,sort_keys=True,indent=2)+'\n')

def main():
    marker=read(ROOT/'trigger'/WK/'notes/vega-uniform/original-ray-retry/immutable-request.json')
    bound=marker.get('tube_wrapper')
    if bound is None:
        print('No repaired tube wrapper requested',flush=True)
        return
    RESULT.mkdir(parents=True,exist_ok=True)
    plan=read(Path(__file__).with_name('plan.json'))
    proof=ROOT/'proof'
    assert subprocess.check_output(['git','-C',str(proof),'rev-parse','HEAD'],text=True).strip()==marker['proof_commit']
    old=plan['original_tube_sidecar']
    assert sha(Path(__file__).read_bytes())==old['optional_wrapper']['checker_sha256']
    assert bound['source']==str(MODULE) and bound['previous_sha256']==old['module_sha256']
    data=(proof/WK/MODULE).read_bytes()
    assert (sha(data),len(data))==(bound['sha256'],bound['bytes']) and sha(data)!=old['module_sha256']
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==bound['git_blob']
    assert re.findall(r'^#print\s+axioms\s+([\w.]+)\s*$',data.decode(),re.M)==PATHS
    assert re.findall(r'^import\s+([\w.]+)\s*$',data.decode(),re.M)==['TubeOriginal','TubeProfiles','TubeScheduleCensus']
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',data.decode())
    original=DEST/'tube-original'/(str(old['artifact'])+'-original.zip')
    if not original.exists() and 'tube_retention' in marker:
        reference=marker['tube_retention']
        raw=base64.b64decode(api('git/blobs/'+reference['zip_git_blob'])['content'])
        assert sha(raw)==old['sha256']
        original.parent.mkdir(parents=True,exist_ok=True);original.write_bytes(raw)
    assert len(original.read_bytes())==old['bytes'] and sha(original.read_bytes())==old['sha256']
    stage=Path(os.environ['RUNNER_TEMP'])/'w113-tube-wrapper-single'
    stage.mkdir()
    shutil.copyfile(FORMAL/'lean-toolchain',stage/'lean-toolchain')
    with ZipFile(original) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        previous=read_zip(z,'modules.json')
        passed,errors=previous['accepted'],previous['errors']
        assert len(passed)==25 and set(errors)=={TARGET}
        hashes={}
        mathlib_imports=set()
        for name,row in passed.items():
            assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',name) and row==read_zip(z,name+'.json') and row['exit']==0
            source,obj,log=[z.read(name+ext) for ext in ('.lean','.olean','.log')]
            assert (sha(source),sha(obj),sha(log))==(row['source_sha256'],row['olean_sha256'],row['stdout_sha256'])
            verify_trace(log,row['axioms'])
            mathlib_imports.update(n for n in re.findall(r'^import\s+([\w.]+)\s*$',source.decode(),re.M) if n.startswith('Mathlib.'))
            assert row['command']==['lean','-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean']
            (stage/(name+'.olean')).write_bytes(obj)
            (stage/(name+'.lean')).write_bytes(source)
            for ext in ('.olean.private','.olean.server','.ir'):
                if name+ext in z.namelist(): (stage/(name+ext)).write_bytes(z.read(name+ext))
            hashes[name]={'source_sha256':sha(source),'olean_sha256':sha(obj)}
        runtime=read_zip(z,'runtime.json')
        for name in ('TubeProfiles','TubeScheduleCensus','TubeOriginal'):
            assert name in hashes
        assert 'VegaCycleTubes.all_original_tubes' in passed['TubeOriginal']['axioms']
    actual=read(DEST/'runtime.json')
    for key in ('zip','sha256','bridge_olean'):
        assert runtime[key]==actual[key]
    assert sha((FORMAL/'H1Bridge.olean').read_bytes())==runtime['bridge_olean']
    env=os.environ.copy()
    exported=read(DEST/'native-search-paths.json')
    assert set(exported)=={'LEAN_PATH','LD_LIBRARY_PATH'}
    env.update(exported)
    env['LEAN_PATH']=os.pathsep.join([str(stage),str(FORMAL),env['LEAN_PATH']])
    cache_path=ROOT/'baseline'/WK/'notes/vega-uniform/check_registered_ray.py'
    spec=importlib.util.spec_from_file_location('original_mathlib_cache',cache_path)
    cache=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cache)
    supplemented=cache.complete_mathlib(env,mathlib_imports)
    (stage/(TARGET+'.lean')).write_bytes(data);(RESULT/(TARGET+'.lean')).write_bytes(data)
    cmd=['lean','-j1','-DautoImplicit=false','-o',TARGET+'.olean',TARGET+'.lean']
    result=subprocess.run(cmd,cwd=stage,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (RESULT/(TARGET+'.log')).write_bytes(result.stdout)
    print('TUBE_WRAPPER_ORIGINAL_NATIVE_STDOUT',flush=True)
    print(result.stdout.decode('utf-8','replace'),flush=True)
    rec={'command':cmd,'exit':result.returncode,'source_sha256':sha(data),'stdout_sha256':sha(result.stdout),
         'original_run':old['run'],'original_artifact':old['artifact'],'original_zip_sha256':old['sha256'],
         'reused_objects':hashes,'source_commit':marker['proof_commit'],'original_runtime':runtime,'supplemented':supplemented,
         'run':int(os.environ['GITHUB_RUN_ID']),'head':os.environ['GITHUB_SHA'],'compiled_modules':[TARGET]}
    record('wrapper-native.json',rec)
    if result.returncode:
        raise RuntimeError('TubeEveryCycle returned a native compiler diagnostic')
    text=result.stdout.decode()
    assert 'sorryAx' not in text
    axioms={}
    for target in PATHS:
        pattern=re.escape(target)+r"'? (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        m=re.search(pattern,text,re.S)
        assert m,target
        used={x.strip() for x in (m[1] or '').split(',') if x.strip()}
        assert used<=ALLOWED
        axioms[target]=sorted(used)
    obj=(stage/(TARGET+'.olean')).read_bytes()
    (RESULT/(TARGET+'.olean')).write_bytes(obj)
    rec.update({'axioms':axioms,'olean_sha256':sha(obj)})
    record('wrapper-native.json',rec)
    print('WHOLE_REGISTERED_66_TUBE_PROFILE_ACCEPTED',rec['olean_sha256'],flush=True)

def read_zip(z,name):
    return json.loads(z.read(name))

if __name__=='__main__':
    main()
