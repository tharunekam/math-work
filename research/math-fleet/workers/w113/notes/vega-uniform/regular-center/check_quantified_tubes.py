"""Validate 25 existing native tube modules and check only the quantified real wrapper."""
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
PROOF=ROOT/'control'/WK
FORMAL=ROOT/'formal'
OUT=ROOT/'original-minima-verdict/tubes'
def sha(data):return hashlib.sha256(data).hexdigest()
def gh(url):return subprocess.check_output(['gh','api','repos/tharunekam/math-work'+url])
def mod(name,path):
    spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m);return m
def run():
    OUT.mkdir(exist_ok=True,parents=True)
    port=mod('physical',Path(__file__).resolve().parent/'check_real_minima.py')
    native=mod('native',ROOT/'evidence'/WK/'notes/vega-deletions/frontier/check_frontier.py')
    reg=mod('cache',PROOF/'notes/vega-uniform/check_registered_ray.py')
    runtime=json.loads((ROOT/'original-minima-verdict/runtime.json').read_bytes())
    assert runtime['zip']==15933753073 and runtime['bridge_olean']==native.BRIDGE and native.sha(FORMAL/'H1Bridge.olean')==native.BRIDGE
    env=dict(os.environ)
    for key,v in runtime['runtime']['vars'].items():
        env[key]=v.replace('@WORK@',str(ROOT)).replace('@TEMP@',os.environ['RUNNER_TEMP'])
    meta=json.loads(gh('/actions/artifacts/15996190138'))
    assert meta['workflow_run']['id']==47652758048 and meta['workflow_run']['head_sha']=='e776dabdc1514a6eedde56f883d9e05407574498'
    assert meta['size_in_bytes']==5829894 and meta['digest']=='sha256:92576bc05c29097cb325d74c2cf9ecd29c7c734f875928d07259a770fc8530de'
    if (ROOT/'original-minima-verdict/evidence/15996190138-ray-original.zip').exists():
        b=(ROOT/'original-minima-verdict/evidence/15996190138-ray-original.zip').read_bytes()
    else:
        b=gh('/actions/artifacts/15996190138/zip')
    assert len(b)==meta['size_in_bytes'] and 'sha256:'+sha(b)==meta['digest']
    z=ZipFile(io.BytesIO(b));assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
    totals=json.loads(z.read('all-results.json'));assert totals['tube_reused']==25 and set(totals['errors'])=={'TubeEveryCycle'}
    class Source:
        def read(self,k):return z.read('tube/'+k)
    source=Source()
    body={}
    imports=set()
    for k in z.namelist():
        if not k.startswith('tube/') or not k.endswith('.olean'):continue
        name=Path(k).stem;rec=json.loads(source.read(name+'.json'));lean=source.read(name+'.lean')
        thms=re.findall(r'^#print\s+axioms\s+([\w.]+)\s*$',lean.decode(),re.M)
        imports.update(re.findall(r'^import\s+([\w.]+)\s*$',lean.decode(),re.M))
        body[name]=port.check_object(source,name,rec,sha(lean),thms,False)
    assert len(body)==25 and 'TubeOriginal' in body and 'TubeProfiles' in body and 'TubeScheduleCensus' in body
    (OUT/'previous-TubeEveryCycle.log').write_bytes(source.read('TubeEveryCycle.log'));z.close()
    n='TubeEveryCycle'
    raw=(PROOF/'notes/vega-uniform/cycle-envelope/tubes'/ (n+'.lean')).read_bytes()
    assert sha(raw)=='dd324a7f07fabb986b07fb15a67015d5327e0315ce5fdd0925ab2884890d2d38'
    imports.update(re.findall(r'^import\s+([\w.]+)\s*$',raw.decode(),re.M))
    reg.complete_mathlib(env,imports)
    thms=['VegaCycleTubes.directionalCost_profile','VegaCycleTubes.every_induced_pentagon_tube']
    assert re.findall(r'^#print\s+axioms\s+([\w.]+)\s*$',raw.decode(),re.M)==thms
    (FORMAL/(n+'.lean')).write_bytes(raw);(OUT/(n+'.lean')).write_bytes(raw);native.OUT=OUT
    try:result=native.compile_module(env,n,thms)
    finally:
        if (OUT/(n+'.log')).exists():print('COMPLETE_TUBE_NATIVE_LOG',(OUT/(n+'.log')).read_text(),flush=True)
    shutil.copyfile(FORMAL/(n+'.olean'),OUT/(n+'.olean'))
    assert result['source_sha256']==sha(raw)
    result={'original_25_modules':body,'all_cycles':66,'schedule_intervals':194,'module':result,'donor_run':47652758048,'donor_sha256':meta['digest']}
    native.record('accepted-all-original-tubes.json',result)
    print('VERIFIED_ALL_ORIGINAL_TUBES',json.dumps(result['module'],sort_keys=True),flush=True)
if __name__=='__main__':run()
