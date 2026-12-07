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
OUT = ROOT/'bispo-native-verdict'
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

def original_modules(it,plan,light):
    o=plan['origin']
    run=it.api('/actions/runs/'+str(o['run']))
    assert (run['head_sha'],run['status'],run['conclusion'],run['run_attempt'])==(o['head'],'completed','success',o['attempt'])
    jobs=it.api('/actions/runs/'+str(o['run'])+'/attempts/1/jobs?per_page=100')['jobs']
    assert any(j['id']==o['job'] and j['conclusion']=='success' for j in jobs)
    art=it.api('/actions/artifacts/'+str(o['artifact']))
    assert art['workflow_run']['id']==o['run'] and art['workflow_run']['head_sha']==o['head']
    assert art['digest']=='sha256:'+o['sha256'] and art['size_in_bytes']==o['bytes']
    raw=ROOT/'positive-vega16.zip'
    it.get_zip(art,raw)
    checked(raw,o['sha256'])
    with zipfile.ZipFile(raw) as z:
        assert len(z.namelist())==len(set(z.namelist()))==31 and z.testzip() is None
        for name,dig in plan['origin_records'].items():
            data=z.read(name)
            assert digest(data)==dig
            (OUT/('original-'+name)).write_bytes(data)
        v=json.loads(z.read('original-support-verdict.json'))
        assert v['verified'] is True and v['higher_source']==plan['checkouts']['consumer']
        m=v['native']
        assert m==json.loads(z.read('Vega16SupportLift.json')) and m['exit']==0
        assert m['source_sha256']==plan['source'] and set(m['axioms'])==set(TARGETS)
        for ext,key in (('.lean','source_sha256'),('.olean','olean_sha256'),('.log','stdout_sha256')):
            data=z.read('Vega16SupportLift'+ext)
            assert digest(data)==m[key]
            (FORMAL/('Vega16SupportLift'+ext)).write_bytes(data)
        upper=json.loads(z.read('upper-archive.json'))
        modules=json.loads(z.read('restored-upper.json'))
        assert upper['files']==plan['original_upper'] and set(modules)=={'H1After04','H1After08','H1Assembly','H1Cell12','H1CellAdditions','H1Cells','H1Complete'}
        for n,record_ in modules.items():
            assert record_['exit']==0
            assert record_['olean_sha256']==light['modules'][n]['olean_sha256']==upper['files'][n+'.olean']
            assert record_['source_sha256']==light['modules'][n]['source_sha256']==upper['files'][n+'.lean']
        package=ROOT/'positive-upper.tar.zst'
        package.write_bytes(z.read('upper-objects.tar.zst'))
        checked(package,upper['sha256'])
        names=subprocess.check_output(['tar','--zstd','-tf',str(package)],text=True).splitlines()
        names=[n.removeprefix('./') for n in names if n not in ('.','./')]
        assert len(names)==len(set(names)) and set(names)==set(upper['files'])
        assert all(Path(n).name==n for n in names)
        out=ROOT/'positive-upper';out.mkdir()
        subprocess.run(['tar','--zstd','-xf',str(package),'-C',str(out)],check=True)
        for n,h in upper['files'].items():
            f=out/n
            assert not f.is_symlink()
            checked(f,h)
            shutil.copyfile(f,FORMAL/n)
        return m

def new_module(name,native,env,plan,accepted):
    row=plan['new_sources'][name+'.lean']
    source=ROOT/'bispo'/WORKER/'notes/higher-vega/bispo-domains'/(name+'.lean')
    checked(source,row['sha256'])
    code=source.read_text()
    assert re.findall(r'^#print axioms ([\w.]+)$',code,re.M)==row['targets']
    assert not re.search(r'\b(?:axiom|sorry|admit|sorryAx)\b',code)
    shutil.copyfile(source,FORMAL/source.name)
    m=native.compile_module(env,name,row['targets'])
    assert m['source_sha256']==row['sha256'] and m['exit']==0 and set(m['axioms'])==set(row['targets'])
    shutil.copyfile(FORMAL/(name+'.olean'),OUT/(name+'.olean'))
    accepted[name]=m
    record('partial-native.json',accepted)
    print('ACCEPTED_BISPO_MODULE',name,json.dumps(m,sort_keys=True),flush=True)
def main():
    OUT.mkdir(exist_ok=True)
    plan=json.loads(PLAN.read_bytes())
    marker=json.loads((ROOT/'trigger'/WORKER/'notes/higher-vega/bispo-domains/native-request.json').read_bytes())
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
    accepted={}
    new_module('BispoMapCore',native,env,plan,accepted)
    new_module('BispoMapWeighted',native,env,plan,accepted)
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
    prior=original_modules(it,plan,original)
    new_module('Bispo16Canonical',native,env,plan,accepted)
    record('accepted-bispo-original.json',{
        'positive':True,'proof_commit':plan['checkouts']['bispo'],'reused_vega16_native':prior,
        'source_domains':11,'new_covered_supports':160,'modules':accepted,
        'scope':'The 11 edge maps are unconditional. The weighted and finite half transports take the published target theorem as a hypothesis.'})
    print('ORIGINAL_BISPO_PHYSICAL',json.dumps(accepted,sort_keys=True),flush=True)

if __name__=='__main__':
    main()
