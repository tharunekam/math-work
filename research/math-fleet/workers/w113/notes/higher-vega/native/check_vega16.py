"""Replay the original normalized Vega13 import closure and check the 16-vertex consumer."""
import base64
import hashlib
import importlib.util
import json
import lzma
import os
import re
import shutil
import subprocess
import zipfile
from pathlib import Path

ROOT = Path(os.environ.get('GITHUB_WORKSPACE', os.getcwd())).resolve()
WORKER = Path('research/math-fleet/workers/w113')
HEAVY = ROOT/'heavy/research/math-fleet/workers/w110/native'
EVIDENCE = ROOT/'evidence'/WORKER
RECORDED = ROOT/'normalized'/WORKER/'release/all-weightings/native-47630315345'
SOURCE = ROOT/'consumer'/WORKER/'notes/higher-vega/Vega16SupportLift.lean'
OUT = ROOT/'higher-verdict'
FORMAL = ROOT/'formal'
PLAN = Path(__file__).with_name('original-imports.json')
TARGETS = ['Vega16Weighted.original_edges','Vega16Weighted.sparse_half','Vega16Weighted.every_mapped_graph']

def digest(data):
    return hashlib.sha256(data).hexdigest()

def checked(path, expected):
    assert path.is_file(), path
    with path.open('rb') as fp:
        assert hashlib.file_digest(fp,'sha256').hexdigest() == expected, path
    return path

def load(name, path, expected):
    checked(path,expected)
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def record(name,value):
    (OUT/name).write_text(json.dumps(value,sort_keys=True,indent=2)+'\n')

def canonical_archive(id_, expected):
    return checked(RECORDED/(str(id_)+'-original.zip'),expected)

def restore_normalized(spec):
    checked(RECORDED/'fully-weighted-verdict.json',spec['normalized_verdict'])
    weighted=json.loads((RECORDED/'fully-weighted-verdict.json').read_bytes())
    with zipfile.ZipFile(canonical_archive(15988973567,spec['parent_zip'])) as z:
        assert z.testzip() is None
        raw=z.read('verified.json')
        assert digest(raw)==weighted['parent_origin']['receipt_sha256']==spec['parent_verdict']
        parent=json.loads(raw)
        assert parent['verified'] is True and parent['exit']==0 and parent['target']=='Vega13Weighted.sparseHalf'
        assert parent['light_original']==parent['light_replayed']
        for ext,key in (('.lean','source_sha256'),('.olean','olean_sha256')):
            data=z.read('Vega13Weighted'+ext)
            assert digest(data)==parent[key]
            (FORMAL/('Vega13Weighted'+ext)).write_bytes(data)
    with zipfile.ZipFile(canonical_archive(15989191638,spec['normalized_zip'])) as z:
        assert z.testzip() is None and z.read('fully-weighted-verdict.json')==(RECORDED/'fully-weighted-verdict.json').read_bytes()
        assert weighted['verified'] is True and set(weighted['modules'])=={'Vega13AllWeights','Vega13AllWeightsOfCases','Vega13SparseHalfOfMap'}
        for name,info in weighted['modules'].items():
            for ext,k in (('.lean','source_sha256'),('.olean','olean_sha256'),('.log','log_sha256')):
                data=z.read(name+ext)
                assert digest(data)==info[k]
                (FORMAL/(name+ext)).write_bytes(data)
            assert all(set(a)<={'propext','Quot.sound','Classical.choice'} for a in info['axioms'].values())
    return parent,weighted

def restore_heavy(heavy,parent,spec):
    directory=HEAVY/'heavy-archive'
    raw=(directory/'manifest.json').read_bytes()
    assert digest(raw)==spec['heavy_manifest']
    manifest=json.loads(raw)
    target=ROOT/'heavy-original.zip'
    with target.open('wb') as out:
        for i,part in enumerate(manifest['parts']):
            name='15932000080.zip.part'+str(i).zfill(3)
            assert part['name']==name
            data=(directory/name).read_bytes()
            assert len(data)==part['size'] and digest(data)==part['sha256']
            assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==part['sha']
            out.write(data)
    assert target.stat().st_size==manifest['zip_bytes']
    checked(target,parent['inputs']['heavy']['zip_sha256'].removeprefix('sha256:'))
    checked(HEAVY/'source-bindings.json',spec['heavy_sources'])
    with zipfile.ZipFile(target) as z:
        assert z.testzip() is None
        actual=heavy.heavy_objects(z,json.loads((HEAVY/'source-bindings.json').read_bytes()),ROOT,OUT)
        assert actual==parent['heavy']
    target.unlink()
    record('verified-heavy.json',actual)

def main():
    OUT.mkdir(exist_ok=True)
    plan=json.loads(PLAN.read_bytes())
    marker=json.loads((ROOT/'trigger'/WORKER/'notes/higher-vega/native-support-request.json').read_bytes())
    assert marker['plan_sha256']==digest(PLAN.read_bytes()) and marker['driver_sha256']==digest(Path(__file__).read_bytes())
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/'recipe',text=True).strip()==marker['recipe_commit']
    for checkout,commit in plan['checkouts'].items():
        assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/checkout,text=True).strip()==commit
    checked(SOURCE,plan['source'])
    code=SOURCE.read_text()
    assert re.findall(r'^#print axioms ([\w.]+)$',code,re.M)==TARGETS
    assert re.findall(r'^import ([\w.]+)$',code,re.M)==['Vega13AllWeights','Batteries.Tactic.OpenPrivate']
    assert not re.search(r'\b(?:axiom|sorry|admit|sorryAx)\b',code)
    it=load('original_integrated',EVIDENCE/'release/final/integrated.py',plan['integrated'])
    native=load('original_frontier',ROOT/'tools'/WORKER/'notes/vega-deletions/frontier/check_frontier.py',plan['frontier'])
    runtime=load('original_runtime',ROOT/'mirror'/WORKER/'checks/native-runtime-preservation/restore_verified_runtime.py',plan['runtime'])
    heavy=load('original_heavy',HEAVY/'verify_parent.py',plan['heavy_loader'])
    native.OUT=OUT
    env=runtime.restore_verified_runtime(native,it)
    parent,weighted=restore_normalized(plan)
    checked(FORMAL/'.lake/build/lib/lean/OMAReductions/R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.olean',weighted['upstream_original_object_sha256'])
    original=heavy.verify_light(it,parent['light_original'])
    regions={}
    for i in (0,4,8):
        entry=it.official_region(i,47513623053,heavy.PROOF)
        assert entry and entry[1]['id']==original['regions'][str(i)]['artifact_id']
        regions[str(i)]=it.recover(i,entry)
        assert regions[str(i)]==original['regions'][str(i)]
    restore_heavy(heavy,parent,plan)
    upper=OUT/'upper'; upper.mkdir(exist_ok=True)
    modules={}
    for name in [*it.REGION_MODULES,'H1After04','H1After08','H1Complete']:
        if name in it.REGION_MODULES:
            source=lzma.decompress(base64.b64decode((EVIDENCE/'bridge'/(name+'.lean.xz.b64')).read_bytes()))
        else:
            folder='release/final' if name=='H1Complete' else 'release/physical/tools/assembly'
            source=(EVIDENCE/folder/(name+'.lean')).read_bytes()
        assert digest(source)==original['modules'][name]['source_sha256']
        (FORMAL/(name+'.lean')).write_bytes(source)
        result=native.compile_module(env,name)
        assert result['olean_sha256']==original['modules'][name]['olean_sha256']
        for suffix in ('.lean','.olean','.olean.private','.olean.server','.ir','.ilean'):
            file=FORMAL/(name+suffix)
            if file.is_file():shutil.copyfile(file,upper/file.name)
        modules[name]=result
    record('restored-upper.json',modules)
    output=OUT/'upper-objects.tar.zst'
    subprocess.run(['tar','--zstd','-cf',str(output),'-C',str(upper),'.'],check=True)
    record('upper-archive.json',{'sha256':native.sha(output),'files':{f.name:native.sha(f) for f in upper.iterdir()},'original_receipt':plan['parent_verdict']})
    shutil.rmtree(upper)
    shutil.copyfile(SOURCE,FORMAL/SOURCE.name)
    result=native.compile_module(env,'Vega16SupportLift',TARGETS)
    assert result['exit']==0 and result['source_sha256']==plan['source'] and set(result['axioms'])==set(TARGETS)
    for suffix in ('.olean','.olean.private','.olean.server','.ir'):
        f=FORMAL/('Vega16SupportLift'+suffix)
        if f.is_file():shutil.copyfile(f,OUT/f.name)
    verdict={'verified':True,'scope':'weighted Vega16 with support contained in a registered map domain, and finite graphs mapping into those domains','native':result,'higher_source':plan['checkouts']['consumer'],'canonical_regions':{n:r['artifact_id'] for n,r in regions.items()},'normalized':weighted['modules'],'original_parent_receipt':plan['parent_verdict'],'seven_upper_assembly_objects':{n:m['olean_sha256'] for n,m in modules.items()},'input_plan_sha256':marker['plan_sha256']}
    record('original-support-verdict.json',verdict)
    print('ORIGINAL_HIGHER_VEGA_VERDICT',json.dumps(verdict,sort_keys=True),flush=True)

if __name__=='__main__':
    main()
