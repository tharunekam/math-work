"""Check the weighted Vega implications using the two accepted regional kernels."""
import base64
import hashlib
import importlib.util
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import zipfile

ROOT=Path(os.environ['GITHUB_WORKSPACE'])
HERE=Path(__file__).resolve().parent
OUT=ROOT/'frontier-verdict'
FORMAL=ROOT/'formal'
WORK=ROOT/'evidence/research/math-fleet/workers/w113'
HEAVY=ROOT/'heavy/research/math-fleet/workers/w110/native'
COMMON=15926585423
COMMON_SHA='a8185a81ed322a4a8caa49a85d3d61da4bcc42261ca11f7107141d2f328b1105'
BRIDGE='096b1d21e5e7c0601d6cfd7fba5edbc6f1dbf21c96bf431143051a6938cde9e5'
REGIONS={4:(15933679048,'6ec33874f51db48a3f155db9f0298e0265a5f377bbcc0889acb2b55cc579d064'),
         8:(15933584887,'2d2607b641dfff7aad76dace63a89794aad76234b0b5a4574b1dd9cf8901ae0c')}
H_ID=15932000080
H_SHA='9af92daadf0ebcb348643c81415230921d60161c13f96c9105c25e3f5395772b'
PARENT='OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1'
LEAN_REV='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'

def need(ok,message):
    if not ok:raise ValueError(message)

def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def record(name,obj):
    (OUT/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')

def load_module(name,src):
    spec=importlib.util.spec_from_file_location(name,src)
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def restore_runtime(it):
    art=it.api('/actions/artifacts/'+str(COMMON))
    need(art['id']==COMMON and art['workflow_run']['id']==47499932264 and
         art['workflow_run']['head_sha']==it.C08_SHA and art['name']=='w113-kernel-shared' and
         art['digest']=='sha256:'+COMMON_SHA,'wrong original runtime')
    archive=ROOT/'common.zip'
    it.get_zip(art,archive)
    with zipfile.ZipFile(archive) as z:
        need(z.namelist()==['kernel-shared.tar.zst'],'wrong original common archive member')
        with z.open('kernel-shared.tar.zst') as data:
            proc=subprocess.Popen(['tar','--zstd','-xf','-'],cwd=ROOT,stdin=subprocess.PIPE)
            try:shutil.copyfileobj(data,proc.stdin,1<<20)
            finally:proc.stdin.close()
            need(proc.wait()==0,'could not restore the original common objects')
    archive.unlink()
    rt=json.loads((ROOT/'support/runtime.json').read_bytes())
    need((rt['formal'],rt['mathlib'],rt['upstream'],rt['github_sha'])==(it.FORMAL_REV,it.MATHLIB,it.BASE,it.C08_SHA)
         and sha(FORMAL/'H1Bridge.olean')==BRIDGE,'wrong runtime or foundational bridge')
    env=dict(os.environ)
    for key,value in rt['vars'].items():env[key]=value.replace('@WORK@',str(ROOT)).replace('@TEMP@',env['RUNNER_TEMP'])
    version=subprocess.check_output(['lean','--version'],env=env,cwd=FORMAL,text=True).strip()
    need(version==rt['lean'] and LEAN_REV in version,'wrong Lean version')
    record('runtime.json',{'zip':COMMON,'sha256':COMMON_SHA,'bridge_olean':BRIDGE,'runtime':rt})
    return env

def compile_module(env,name,targets=()):
    source=FORMAL/(name+'.lean');obj=FORMAL/(name+'.olean');log=OUT/(name+'.log')
    cmd=['lean','-j1','-DautoImplicit=false','-o',obj.name,source.name]
    with log.open('wb') as f:rc=subprocess.run(cmd,cwd=FORMAL,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
    entry={'command':cmd,'exit':rc,'source_sha256':sha(source),'stdout_sha256':sha(log),'axioms':{}}
    if rc:
        record(name+'-failed.json',entry)
        raise RuntimeError(name+' failed: '+log.read_text()[-2800:])
    entry['olean_sha256']=sha(obj)
    trace=log.read_text()
    for decl in targets:
        m=re.search(re.escape(decl)+r"'? depends on axioms:\s*\[([^\]]*)\]",trace,re.S)
        if m:axs=sorted(x.strip() for x in m[1].split(',') if x.strip())
        else:
            need(re.search(re.escape(decl)+r"'? does not depend on any axioms",trace),'missing axiom report: '+decl)
            axs=[]
        need(set(axs)<={'propext','Quot.sound','Classical.choice'},'unapproved axiom: '+decl)
        entry['axioms'][decl]=axs
    shutil.copyfile(source,OUT/source.name)
    record(name+'.json',entry)
    return entry

def frontier(it,heavy,env):
    regions={}
    for n,(aid,h) in REGIONS.items():
        item=it.official_region(n,0,'')
        need(item and item[1]['id']==aid and item[1]['digest']=='sha256:'+h,'unverified native region')
        regions[n]=it.recover(n,item)
    record('regions.json',regions)
    binding=HEAVY/'source-bindings.json'
    need(sha(binding)=='3287fb423ab5b431e977086dea5779a9bd290da1ae5215a8b1412733a8f8521d','wrong heavy sources')
    heavy.OUT.mkdir(exist_ok=True)
    original=heavy.get_original(it,{'heavy':{'artifact_id':H_ID,'zip_sha256':'sha256:'+H_SHA}},'heavy',heavy.HEAVY_RUN,
                                heavy.HEAVY_HEAD,'w110-heavy-closed-and-parent-'+heavy.HEAVY_HEAD)
    with zipfile.ZipFile(original) as z:hr=heavy.heavy_objects(z,json.loads(binding.read_bytes()),ROOT,OUT)
    original.unlink();record('heavy.json',hr)
    modules={}
    for name in it.REGION_MODULES:
        original=WORK/'bridge'/(name+'.lean.xz.b64')
        (FORMAL/(name+'.lean')).write_bytes(lzma.decompress(base64.b64decode(original.read_bytes())))
        modules[name]=compile_module(env,name)
    for name in ('H1After04','H1After08'):
        shutil.copyfile(WORK/'release/physical/tools/assembly'/(name+'.lean'),FORMAL/(name+'.lean'))
        modules[name]=compile_module(env,name)
    shutil.copyfile(HERE/'Vega13Frontier.lean',FORMAL/'Vega13Frontier.lean')
    decls=['W113Vega13.h1_of_cell00','Vega13Weighted.base_of_cell00']
    modules['Vega13Frontier']=compile_module(env,'Vega13Frontier',decls)
    shutil.copyfile(FORMAL/'Vega13Frontier.olean',OUT/'Vega13Frontier.olean')
    record('accepted-frontier.json',{'verified':True,'hypothesis':'W113Vega13.ChildRouter.SolvesCell 0',
           'conclusions':[it.TYPE,PARENT+'.H1'],'regions':regions,'heavy_zip':H_ID,'modules':modules})

def restriction(env):
    upstream=ROOT/'upstream/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean'
    need(sha(upstream)=='42bb19617e0b30b6ae2ff801969fccc22b39ec055e804e52c8983607510eedbb','different upstream statements')
    modules={}
    for name in ('VegaEmbeddingCore','VegaEmbeddingRegistered'):
        source=HERE.parent/(name+'.lean')
        shutil.copyfile(source,FORMAL/(name+'.lean'))
        if name=='VegaEmbeddingCore':
            text=source.read_text()
            literal=text[text.index('def H1 : Prop :='):text.index('abbrev V (i')].rstrip()
            need(literal in upstream.read_text(),'registered H1 or H2 changed')
        decl='Vega13Embedding.'+('base_of_higher' if name.endswith('Core') else 'registered_base_of_higher')
        modules[name]=compile_module(env,name,[decl])
        shutil.copyfile(FORMAL/(name+'.olean'),OUT/(name+'.olean'))
    record('accepted-restriction.json',{'verified':True,'type':PARENT+'.H2 → '+PARENT+'.H1',
           'registered_source_sha256':sha(upstream),'modules':modules})

def main():
    OUT.mkdir(exist_ok=True)
    path=WORK/'release/final/integrated.py'
    need(sha(path)=='125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc','regional verifier changed')
    it=load_module('native_regions',path)
    heavy=load_module('native_heavy',HEAVY/'verify_parent.py')
    env=restore_runtime(it)
    failures=[]
    for name,action in [('frontier',lambda:frontier(it,heavy,env)),('restriction',lambda:restriction(env))]:
        try:action()
        except (OSError,ValueError,RuntimeError,subprocess.SubprocessError) as exc:
            failures.append({'target':name,'reason':str(exc)})
            record('errors.json',failures)
    need(not failures,'one or more native verifications failed: '+str(failures))

if __name__=='__main__':main()
