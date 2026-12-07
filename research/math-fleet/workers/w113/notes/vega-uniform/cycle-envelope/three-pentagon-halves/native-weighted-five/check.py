"""Check the immutable arbitrary-weighted C5 proof after its original prerequisites pass."""
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import zipfile
from datetime import datetime
from pathlib import Path

ROOT = Path(os.environ['GITHUB_WORKSPACE'])
WORKER = Path('research/math-fleet/workers/w113')
FOLDER = Path('notes/vega-uniform/cycle-envelope/three-pentagon-halves')
PROOF = ROOT/'proof'/WORKER
SUPPORT = ROOT/'producer-source'/WORKER
EVIDENCE = ROOT/'evidence'/WORKER
RECIPE = ROOT/'recipe'/WORKER/FOLDER/'native-weighted-five'
OUT = ROOT/'weighted-five-verdict'
INPUT = OUT/'inputs'
OBJECTS = INPUT/'verified-modules'
FORMAL = ROOT/'formal'
EXPECTED_REGISTRY = '6c3d43043d4970359408e776ef68c6507503052be6714e6deccb401a45f1a5c0'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def gitblob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+bytes(1)+data).hexdigest()

def meta(path):
    return json.loads(path.read_bytes())

def save(path, data):
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')

def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def pinned_file(path, digest):
    b=path.read_bytes()
    assert sha(b)==digest, str(path)
    return b

def git_head(path):
    return subprocess.check_output(['git','rev-parse','HEAD'],cwd=path,text=True).strip()

def config():
    marker=meta(ROOT/'trigger'/WORKER/FOLDER/'native-weighted-five-request.json')
    plan=json.loads(pinned_file(RECIPE/'plan.json',marker['plan_sha256']))
    assert plan['proof_commit']=='645e086a0ab36133edfde5448dceabcd2b46d147'
    assert git_head(ROOT/'recipe')==marker['recipe_commit']
    assert git_head(ROOT/'proof')==plan['proof_commit']
    assert git_head(ROOT/'producer-source')==plan['producer']['recipe_commit']
    assert git_head(ROOT/'evidence')=='28b5bd311f2ac063f1be26300f7bf4eb21fafe95'
    pinned_file(Path(__file__),plan['runner_sha256'])
    integrated=EVIDENCE/'release/final/integrated.py'
    earlier=SUPPORT/'notes/vega-uniform/regular-center/check_real_minima.py'
    pinned_file(integrated,plan['runtime_tools']['integrated'])
    pinned_file(earlier,plan['runtime_tools']['producer_helper'])
    it=load('w113_c5_integrated',integrated)
    reuse=load('w113_c5_prior',earlier)
    reuse.SOURCE=SUPPORT
    reuse.OUT=OUT
    source_plan=SUPPORT/'notes/vega-uniform/regular-center/real-native-plan.json'
    prior=json.loads(pinned_file(source_plan,plan['producer']['source_plan_sha256']))
    assert prior['runtime']==plan['common']
    return marker,plan,prior,it,reuse

def authenticated_archive(it,proof,expected,prefix,branch,label):
    run=it.api('/actions/runs/'+str(proof['run']))
    assert (run['head_sha'],run['head_branch'],run['path'],run['name'],run['status'],run['run_attempt'])==(
        proof['head'],branch,expected['path'],expected['name'],'completed',proof['attempt'])
    assert run['conclusion'] in ('success','failure'),run['conclusion']
    jobs=it.api('/actions/runs/'+str(run['id'])+'/attempts/'+str(proof['attempt'])+'/jobs?per_page=100')['jobs']
    job=next(j for j in jobs if j['id']==proof['job'])
    assert job['status']=='completed' and job['conclusion'] in ('success','failure') and job['head_sha']==proof['head']
    art=it.api('/actions/artifacts/'+str(proof['artifact']))
    assert art['workflow_run']['id']==proof['run'] and art['workflow_run']['head_sha']==proof['head']
    assert not art['expired'] and (art['name'],art['digest'],art['size_in_bytes'])==(
        prefix+proof['head'],'sha256:'+proof['sha256'],proof['bytes'])
    def instant(value):
        return datetime.fromisoformat(value.replace('Z','+00:00'))
    assert instant(job['started_at'])<=instant(art['created_at'])<=instant(job['completed_at'])
    dst=ROOT/(label+'.zip')
    it.get_zip(art,dst)
    assert dst.stat().st_size==proof['bytes'] and sha(dst.read_bytes())==proof['sha256']
    with zipfile.ZipFile(dst) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
    save(INPUT/(label+'-provenance.json'),{'run':proof['run'],'head':proof['head'],'attempt':proof['attempt'],
        'job':proof['job'],'job_conclusion':job['conclusion'],'archive':art['id'],'archive_sha256':proof['sha256'],
        'bytes':proof['bytes'],'artifact_name':art['name'],'created':art['created_at'],'url':art['archive_download_url']})
    return dst

def validate_sources(plan):
    registry_path=PROOF/FOLDER/'weighted-five-lean-registry.json'
    registry=json.loads(pinned_file(registry_path,EXPECTED_REGISTRY))
    assert gitblob(registry_path.read_bytes())==plan['source_registry_git_blob']
    assert registry['theorems']==plan['root_theorems']
    scientific={m['name']+'.lean':m['sha256'] for m in plan['compile'] if m['name'].startswith('WeightedFive')}
    assert len(scientific)==10 and scientific=={r['name']:r['sha256'] for r in registry['native_sources']}
    copied={}
    known={p['name'] for p in plan['compile']}
    for m in plan['compile']:
        raw=pinned_file(PROOF/m['source'],m['sha256'])
        assert Path(m['source']).name==m['name']+'.lean' and gitblob(raw)==m['git_blob']
        code=raw.decode()
        assert re.findall(r'^import\s+([\w.]+)\s*$',code,re.M)==m['imports']
        assert re.findall(r'^#print axioms\s+([\w.]+)\s*$',code,re.M)==m['theorems']
        assert all(n in copied for n in m['imports'] if n in known),m['name']
        assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',code)
        (OUT/(m['name']+'.lean')).write_bytes(raw)
        copied[m['name']]=m['sha256']
    shutil.copyfile(registry_path,INPUT/registry_path.name)
    for n in plan['numerical']:
        raw=pinned_file(PROOF/FOLDER/n['name'],n['sha256'])
        assert gitblob(raw)==n['git_blob']
        (INPUT/n['name']).write_bytes(raw)
    replay=INPUT/'verify_weighted_five.mjs'
    data=INPUT/'weighted-five-exact.json'
    exact=json.loads(subprocess.check_output(['node',replay,data]))
    assert exact['states']==112 and exact['grids']==meta(data)['grids']
    pol=INPUT/'weighted-five-polynomials.json'
    quadratic=json.loads(subprocess.check_output(['node',INPUT/'verify_weighted_five_polynomials.mjs',pol]))
    assert quadratic=={'endpoints':80,'product':50,'impossible':30,'monomials':140,'quadraticProbes':15}
    generated=ROOT/'weighted-five-regenerated'
    generated.mkdir()
    subprocess.run(['node',INPUT/'emit_weighted_five_lower.mjs',pol,generated],check=True)
    expected={'WeightedFiveDefs','WeightedFiveLower'}|{'WeightedFivePivot'+str(i) for i in range(5)}
    assert {f.stem for f in generated.iterdir()}==expected
    assert all((generated/(n+'.lean')).read_bytes()==(OUT/(n+'.lean')).read_bytes() for n in expected)
    save(OUT/'exact-replay.json',{'grids':exact,'polynomials':quadratic,'regenerated':sorted(expected),'sources':copied})

def keep_object(reuse,z,row,entry,archive_id):
    n=row['name']
    assert z.read(n+'.lean')==(SUPPORT/row['source']).read_bytes()
    good=reuse.check_object(z,n,entry,row['sha256'],row['theorems'],False)
    assert good['object_sha256']==row['object_sha256']==sha((OBJECTS/(n+'.olean')).read_bytes())
    for ext in ('.olean.private','.olean.server','.ir'):
        if n+ext in z.namelist():
            (OBJECTS/(n+ext)).write_bytes(z.read(n+ext))
    for ext in ('.json','.log'):
        (OBJECTS/(n+ext)).write_bytes(z.read(n+ext))
    return dict(good,archive=archive_id)

def restore_weighted_predecessor(plan,it):
    origin=plan['repair_origin']
    expected={'path':'.github/workflows/w113-original-arbitrary-weighted-c5.yml',
              'name':'W113 check the exact arbitrary weighted five-cycle minima on the original graph'}
    assert origin['artifact']==16026840967 and origin['run']==47710488940
    dst=authenticated_archive(it,origin,expected,'w113-original-arbitrary-weighted-c5-',
                              plan['allowed_branch'],'weighted-first-native')
    shutil.copyfile(dst,INPUT/'16026840967-original.zip')
    positive={'GeneralFibreLift','CyclicFibreGeneral','WeightedFiveDefs'}
    with zipfile.ZipFile(dst) as z:
        status=json.loads(z.read('module-status.json'))
        assert set(status['accepted'])==positive
        all_names={row['name'] for row in plan['compile']}
        assert set(status['failed'])==all_names-positive
        for row in plan['compile']:
            n=row['name']
            if n not in positive:
                if n.startswith('WeightedFivePivot'):
                    old=z.read(n+'.log')
                    assert b'error:' in old and n+'.lean' in old.decode()
                    (INPUT/(n+'-original.log')).write_bytes(old)
                continue
            m=status['accepted'][n]
            source=z.read(n+'.lean')
            obj=z.read(n+'.olean')
            log=z.read(n+'.log')
            assert m==json.loads(z.read(n+'.json')) and m['exit']==0
            assert source==(OUT/(n+'.lean')).read_bytes()
            assert sha(source)==row['sha256']==m['source_sha256']
            assert m['command']==['lean','-j1','-DautoImplicit=false','-o',n+'.olean',n+'.lean']
            assert sha(obj)==m['olean_sha256'] and sha(log)==m['stdout_sha256']
            assert set(m['axioms'])==set(row['theorems']) and b'sorryAx' not in log
            for decl,axes in m['axioms'].items():
                assert decl.encode() in log and set(axes)<={'Classical.choice','propext','Quot.sound'}
            for suffix,raw in (('.olean',obj),('.log',log),('.json',z.read(n+'.json'))):
                (OUT/(n+suffix)).write_bytes(raw)
            for ext in ('.olean.private','.olean.server','.ir'):
                if n+ext in z.namelist():
                    (OUT/(n+ext)).write_bytes(z.read(n+ext))
            print('ORIGINAL_ACCEPTED '+n+' '+json.dumps(m,sort_keys=True),flush=True)
        save(INPUT/'prior-positive-weighted-modules.json',status['accepted'])

def gate():
    OUT.mkdir(exist_ok=True)
    OBJECTS.mkdir(parents=True,exist_ok=True)
    marker,plan,prior,it,reuse=config()
    validate_sources(plan)
    save(INPUT/'activation.json',marker)
    shutil.copyfile(RECIPE/'plan.json',INPUT/'plan.json')
    reuse.FORMAL=OBJECTS
    dep=plan['producer']
    donor=marker['producer']
    dst=authenticated_archive(it,donor,dep,dep['artifact_prefix'],plan['allowed_branch'],'two-outlet')
    verified={}
    fallback={}
    with zipfile.ZipFile(dst) as z:
        result=json.loads(z.read('cyclic-verdict.json'))
        assert result['verified'] is True and not result['errors']
        assert (result['theorem'],result['target_module'],result['group'],result['trigger_commit'],result['recipe_commit'])==(
            dep['cyclic_target'],'CyclicFibrePhysical','cyclic',donor['head'],dep['recipe_commit'])
        assert (result['formal'],result['mathlib'],result['registered_bridge_olean'])==(
            plan['common']['formal'],plan['common']['mathlib'],plan['common']['registered_bridge_object_sha256'])
        status=json.loads(z.read('module-status.json'))['accepted']
        (INPUT/'cyclic-verdict.json').write_bytes(z.read('cyclic-verdict.json'))
        for row in plan['prerequisites']:
            n=row['name']
            entry=status.get(n)
            if row['group']=='cyclic':
                assert entry==result['modules'][n] and entry['exit']==0
            if entry is None or 'reused_original' in entry:
                assert n in ('BoxEndpoint','BoxPolicy')
                fallback[n]=entry
                continue
            verified[n]=keep_object(reuse,z,row,entry,donor['artifact'])
        if any(entry and 'reused_original' in entry for entry in fallback.values()):
            original=json.loads(z.read('optional-original-box.json'))
            assert original['source_run']==dep['fallback']['run']
            assert original['artifact_id']==marker['box_fallback']['artifact']
            assert original['zip_sha256']=='sha256:'+marker['box_fallback']['sha256']
            (INPUT/'optional-original-box.json').write_bytes(z.read('optional-original-box.json'))
    if fallback:
        extra=marker['box_fallback']
        assert extra['run']==dep['fallback']['run'] and extra['head']==dep['fallback']['head']
        op=ROOT/'box-origin'/WORKER/'checks/original-ray-minimum/47545933837/15951125555.zip'
        assert git_head(ROOT/'box-origin')=='be851f75a6055a854f811f3684c124a72118204a'
        assert extra['job']==145754426398 and extra['artifact']==15951125555
        assert sha(op.read_bytes())==extra['sha256']=='e52f251e1429d2fba3d698a09a5e4731a8e07b176de3af453b86524a12c6158a'
        assert op.stat().st_size==extra['bytes']==7214908
        save(INPUT/'original-box-provenance.json',dict(extra,retained_commit=git_head(ROOT/'box-origin')))
        with zipfile.ZipFile(op) as z:
            accepts=json.loads(z.read('modules.json'))['accepted']
            for row in plan['prerequisites']:
                n=row['name']
                if n not in fallback: continue
                verified[n]=keep_object(reuse,z,row,accepts[n],extra['artifact'])
                if fallback[n]:
                    retained=fallback[n]['reused_original']
                    assert all(verified[n][k]==retained[k] for k in retained)
    assert set(verified)=={r['name'] for r in plan['prerequisites']}
    assert dep['cyclic_target'] in verified['CyclicFibrePhysical']['axioms']
    save(INPUT/'prerequisites.json',verified)
    restore_weighted_predecessor(plan,it)

def fill_cache(env,imports,revision):
    roots=[Path(s) if Path(s).is_absolute() else FORMAL/s for s in env['LEAN_PATH'].split(':') if s]
    needed={n for n in imports if n.startswith(('Mathlib.','Batteries.'))}
    missing=sorted(n for n in needed if not any((r/(n.replace('.','/')+'.olean')).is_file() for r in roots))
    if not missing: return []
    repo=ROOT/'weighted-five-mathlib'
    repo.mkdir()
    for cmd in (['git','init','-q'],['git','fetch','-q','--no-tags','--depth=1',
                'https://github.com/leanprover-community/mathlib4.git',revision],
                ['git','checkout','-q','--detach','FETCH_HEAD']):
        subprocess.run(cmd,cwd=repo,check=True)
    assert git_head(repo)==revision
    maths=[m for m in missing if m.startswith('Mathlib.')]
    if maths: subprocess.run(['lake','exe','cache','get',*maths],cwd=repo,check=True)
    for name in missing:
        if name.startswith('Batteries.'):
            subprocess.run(['lake','build','+'+name],cwd=repo,check=True)
    extra=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=repo,text=True).strip()
    for item in extra.split(':'):
        if not item: continue
        source=(repo/item).resolve()
        if not source.is_dir(): continue
        for namespace in source.iterdir():
            if not namespace.is_dir(): continue
            target=next((r/namespace.name for r in roots if (r/namespace.name).is_dir()),None)
            if target:
                for file in namespace.rglob('*'):
                    if file.is_file():
                        dst=target/file.relative_to(namespace)
                        if not dst.exists():
                            dst.parent.mkdir(parents=True,exist_ok=True)
                            dst.symlink_to(file)
        env['LEAN_PATH']+=':'+str(source)
    return missing

def compile_all():
    marker,plan,prior,it,reuse=config()
    checked=meta(INPUT/'prerequisites.json')
    front=EVIDENCE/'notes/vega-deletions/frontier/check_frontier.py'
    pinned_file(front,plan['runtime_tools']['frontier'])
    native=load('w113_c5_frontier',front)
    native.OUT=OUT
    runtime=ROOT/'mirror'/WORKER/'checks/native-runtime-preservation/restore_verified_runtime.py'
    pinned_file(runtime,plan['runtime_tools']['mirror'])
    env=load('w113_weighted_five_runtime',runtime).restore_verified_runtime(native,it)
    rt=meta(OUT/'runtime.json'); common=plan['common']
    assert (rt['zip'],rt['sha256'],rt['runtime']['formal'],rt['runtime']['mathlib'])==(
        common['artifact_id'],common['zip_sha256'],common['formal'],common['mathlib'])
    pinned_file(FORMAL/'H1Bridge.lean',common['registered_bridge_source_sha256'])
    pinned_file(FORMAL/'H1Bridge.olean',common['registered_bridge_object_sha256'])
    reuse.FORMAL=FORMAL
    reuse.restore_support(prior)
    for n,meta_ in checked.items():
        for ext,key in (('.lean','source_sha256'),('.olean','object_sha256')):
            source=OBJECTS/(n+ext)
            pinned_file(source,meta_[key])
            shutil.copyfile(source,FORMAL/source.name)
        for ext in ('.olean.private','.olean.server','.ir'):
            source=OBJECTS/(n+ext)
            if source.is_file(): shutil.copyfile(source,FORMAL/source.name)
    imports={i for row in plan['compile']+plan['prerequisites'] for i in row['imports']}
    supplements=fill_cache(env,imports,common['mathlib'])
    accepted=meta(INPUT/'prior-positive-weighted-modules.json')
    failed={}
    for n,m in accepted.items():
        for ext,key in (('.lean','source_sha256'),('.olean','olean_sha256')):
            origin=OUT/(n+ext)
            pinned_file(origin,m[key])
            shutil.copyfile(origin,FORMAL/origin.name)
        for ext in ('.olean.private','.olean.server','.ir'):
            origin=OUT/(n+ext)
            if origin.is_file(): shutil.copyfile(origin,FORMAL/origin.name)
    for row in plan['compile']:
        n=row['name']
        if n in accepted: continue
        blocked=sorted(set(row['imports']) & failed.keys())
        if blocked:
            failed[n]={'blocked_by':blocked}
        else:
            shutil.copyfile(OUT/(n+'.lean'),FORMAL/(n+'.lean'))
            try:
                m=native.compile_module(env,n,row['theorems'])
                assert m['exit']==0 and m['source_sha256']==row['sha256']
                assert 'sorryAx' not in (OUT/(n+'.log')).read_text()
                shutil.copyfile(FORMAL/(n+'.olean'),OUT/(n+'.olean'))
                accepted[n]=m
            except (AssertionError,OSError,ValueError,RuntimeError,subprocess.SubprocessError) as exc:
                failed[n]={'error':repr(exc)}
        save(OUT/'module-status.json',{'accepted':accepted,'failed':failed})
    assert not failed and len(accepted)==12,failed
    roots={t:mod for mod,m in accepted.items() for t in m['axioms'] if t in plan['root_theorems']}
    assert set(roots)==set(plan['root_theorems'])
    version=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
    assert common['lean_revision'] in version
    save(OUT/'accepted-original.json',{'native_exit':0,'trigger':os.environ['GITHUB_SHA'],'recipe':marker['recipe_commit'],
        'proof_commit':plan['proof_commit'],'source_registry_sha256':EXPECTED_REGISTRY,
        'original_graph_maps':42,'pivot_cases':80,'registered_roots':roots,'runtime':common,'lean':version,
        'cache_supplements':supplements,'prerequisites':checked,'modules':accepted})
    manifest={str(f.relative_to(OUT)):sha(f.read_bytes()) for f in sorted(OUT.rglob('*')) if f.is_file()}
    save(OUT/'sha256s.json',manifest)

if __name__=='__main__':
    {'gate':gate,'compile':compile_all}[sys.argv[1]]()
