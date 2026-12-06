"""Consume the immutable weighted-cut native output and check both original physical minima."""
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

ROOT = Path(os.environ['GITHUB_WORKSPACE'])
WORKER = Path('research/math-fleet/workers/w113')
SOURCE = ROOT / 'control' / WORKER
HERE = SOURCE / 'notes/vega-uniform/regular-center'
FORMAL = ROOT / 'formal'
OUT = ROOT / 'original-minima-verdict'
ALLOWED = {'propext','Classical.choice','Quot.sound'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def record(name, obj):
    (OUT / name).write_text(json.dumps(obj, sort_keys=True, indent=2)+'\n')

def load(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def check_object(z, name, observed, source_hash, targets, producer_style):
    source, binary, log = [z.read(name+s) for s in ('.lean','.olean','.log')]
    assert json.loads(z.read(name+'.json')) == observed
    assert observed['exit'] == 0 and observed['command'] == [
        'lean','-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean']
    assert observed['source_sha256'] == source_hash == sha(source)
    assert sha(binary) == observed['object_sha256' if producer_style else 'olean_sha256']
    assert sha(log) == observed['log_sha256' if producer_style else 'stdout_sha256']
    assert set(observed['axioms']) == set(targets)
    text = log.decode()
    assert 'sorryAx' not in text
    for theorem, axioms in observed['axioms'].items():
        prefix = re.escape(theorem)+r"'? "
        match = re.search(prefix+r'depends on axioms:\s*\[([^\]]*)\]',text,re.S)
        if match:
            actual = sorted(a.strip() for a in match[1].split(',') if a.strip())
        else:
            assert re.search(prefix+r'does not depend on any axioms',text), theorem
            actual = []
        assert set(actual)<=ALLOWED and actual==sorted(axioms)
    (FORMAL/(name+'.lean')).write_bytes(source)
    (FORMAL/(name+'.olean')).write_bytes(binary)
    return {'source_sha256':source_hash,'object_sha256':sha(binary),'log_sha256':sha(log),'axioms':observed['axioms']}

def restore_cuts(it, plan, marker):
    expected = plan['producer']
    run = it.api('/actions/runs/'+str(expected['id']))
    assert (run['head_sha'],run['head_branch'],run['name'],run['path'],run['status'],run['conclusion']) == (
        expected['head'],expected['branch'],expected['name'],expected['path'],'completed','success')
    artifacts = [a for a in it.artifacts(run['id']) if a['name']==expected['artifact_name'] and not a['expired']]
    assert len(artifacts)==1
    art = artifacts[0]
    assert marker['producer_run']==run['id'] and marker['producer_head']==run['head_sha']
    assert (art['id'],art['digest'],art['size_in_bytes']) == (
        marker['artifact_id'],'sha256:'+marker['artifact_sha256'],marker['artifact_bytes'])
    dst = ROOT/'regular-cut-input.zip'
    it.get_zip(art,dst)
    index = HERE/'cut-source-hashes.json'
    assert sha(index.read_bytes())==expected['source_hash_index_sha256']
    sources = read(index)
    assert len(sources)==expected['generated_module_count']
    for n in ('RegularCenterKernel','RegularPentagonPacking'):
        sources[n] = sha((HERE/(n+'.lean')).read_bytes())
    with zipfile.ZipFile(dst) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        result = json.loads(z.read('complete.json'))
        assert (result['exit'],result['source_commit'],result['target'],result['masks'],result['maximum_cut'],
                result['ordinary_cuts_at_most'],result['exceptional_masks'],result['restoring_moves']) == (
            0,run['head_sha'],'VegaRegularPacking.Census.extremal_iff',8192,168,166,8,48)
        assert result['source_registry_sha256']==expected['source_registry_sha256']
        assert result['original_object_sha256']==sha((FORMAL/'C00PrimitiveGuard.olean').read_bytes())
        assert result['original_source_sha256']==sha((FORMAL/'C00PrimitiveGuard.lean').read_bytes())
        assert plan['runtime']['lean_revision'] in result['version']
        assert set(result['modules'])==set(sources) and len(sources)==expected['native_module_count']
        helpers = {}
        for n,h in sources.items():
            raw = z.read(n+'.lean')
            targets = re.findall(r'^#print axioms ([\w.]+)$',raw.decode(),re.M)
            helpers[n] = check_object(z,n,result['modules'][n],h,targets,True)
        assert result['target'] in helpers['RegularCutComplete']['axioms']
        assert 'VegaRegularPacking.Census.bound_or_listed' in helpers['RegularCutComplete']['axioms']
        (OUT/'original-cut-complete.json').write_bytes(z.read('complete.json'))
    record('original-cut-objects.json',{'run':run['id'],'head':run['head_sha'],'artifact':art['id'],
        'zip_sha256':marker['artifact_sha256'],'modules':helpers})
    dst.unlink()

def restore_support(plan):
    evidence = {}
    for name in ('C00PrimitiveGuard','RayMaskBits','C5Polynomial'):
        spec=plan['restored'][name]
        prefix=SOURCE/spec['prefix']
        receipt=Path(str(prefix)+'.json').read_bytes()
        assert sha(receipt)==spec['receipt_sha256']
        meta=json.loads(receipt)
        assert meta.get('exit_code',meta.get('native_exit'))==0
        assert plan['runtime']['lean_revision'] in meta.get('lean',meta.get('compiler',''))
        source=(SOURCE/spec['source']).read_bytes()
        obj=lzma.decompress(Path(str(prefix)+'.olean.xz').read_bytes())
        assert sha(source)==meta['source_sha256'] and sha(obj)==meta['object_sha256']
        if name=='RayMaskBits':
            assert sha(Path(str(prefix)+'.log').read_bytes())==meta['log_sha256']
            assert meta['dependency_objects']['C00PrimitiveGuard']==evidence['C00PrimitiveGuard']['object_sha256']
        if name=='C5Polynomial':
            assert Path(str(prefix)+'.log').read_text()==meta['stdout']
            assert meta['original_bridge_sha256']==plan['runtime']['registered_bridge_object_sha256']
        (FORMAL/(name+'.lean')).write_bytes(source)
        (FORMAL/(name+'.olean')).write_bytes(obj)
        evidence[name]={'source_sha256':sha(source),'object_sha256':sha(obj),'receipt_sha256':sha(receipt)}
    n='Transport'
    spec=plan['restored'][n]
    packet=SOURCE/spec['archive']
    assert sha(packet.read_bytes())==spec['archive_sha256']
    with zipfile.ZipFile(packet) as z:
        assert z.testzip() is None and len(set(z.namelist()))==len(z.namelist())
        original=json.loads(z.read('modules.json'))['accepted'][n]
        evidence[n]=check_object(z,n,original,spec['source_sha256'],['VegaTransport.transfer'],False)
        assert evidence[n]['object_sha256']==spec['object_sha256']
        assert sha((SOURCE/spec['source']).read_bytes())==spec['source_sha256']
    record('restored-support.json', evidence)

def optional_box(it, plan):
    dep=plan['optional_box']
    out={}
    packet=ROOT/'optional-box.zip'
    try:
        run=it.api('/actions/runs/'+str(dep['run']))
        assert (run['head_sha'],run['head_branch'],run['path'])==(dep['head'],plan['worker_branch'],dep['path'])
        candidates=[a for a in it.artifacts(run['id']) if not a['expired'] and a['name']==dep['artifact_name']]
        if candidates:
            assert len(candidates)==1
            it.get_zip(candidates[0],packet)
            with zipfile.ZipFile(packet) as z:
                assert z.testzip() is None
                passed=json.loads(z.read('modules.json'))['accepted'] if 'modules.json' in z.namelist() else {}
                for m in plan['modules']:
                    n=m['name']
                    if n in ('BoxEndpoint','BoxPolicy') and n in passed:
                        if n=='BoxPolicy' and 'BoxEndpoint' not in out:continue
                        if passed[n].get('source_sha256')!=m['sha256']:continue
                        out[n]=check_object(z,n,passed[n],m['sha256'],m['theorems'],False)
            record('optional-original-box.json',{'source_run':run['id'],'artifact_id':candidates[0]['id'],
                'zip_sha256':candidates[0]['digest'],'reused':out})
    except (OSError,ValueError,KeyError,AssertionError,subprocess.SubprocessError,zipfile.BadZipFile) as exc:
        record('optional-box-fallback.json',{'source_run':dep['run'],'reason':repr(exc),'retained':sorted(out)})
    finally:
        if packet.exists():packet.unlink()
    return out

def restore_predecessor(it, plan, box):
    donor = plan['prior_attempt']
    run = it.api('/actions/runs/'+str(donor['run']))
    assert (run['head_sha'],run['path'],run['status'],run['conclusion'],run['run_attempt']) == (
        donor['head'],donor['workflow'],'completed','failure',1)
    candidates = [a for a in it.artifacts(run['id']) if a['id']==donor['artifact'] and not a['expired']]
    assert len(candidates)==1
    art=candidates[0]
    assert (art['name'],art['digest'],art['size_in_bytes'])==(donor['name'],'sha256:'+donor['sha256'],donor['bytes'])
    packet=OUT/'original-real-minima.zip'
    it.get_zip(art,packet)
    assert sha(packet.read_bytes())==donor['sha256']
    verified={}
    originals={}
    with zipfile.ZipFile(packet) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        state=json.loads(z.read('module-status.json'))
        assert set(state['accepted'])=={'BoxPolicy','BoxEndpoint','RegularEdgeBound','CyclicFibreKernel','RegularPolicyData'}
        roots={name for name,val in state['errors'].items() if 'diagnostic' in val}
        assert roots=={'RegularPolicyCut','BalancedFiveCollapse'}
        for name in roots:
            raw=z.read(name+'.log')
            (OUT/('previous-'+name+'.log')).write_bytes(raw)
            print('ORIGINAL_SOURCE_DIAGNOSTICS',name,raw.decode(),flush=True)
        table={m['name']:m for m in plan['modules']}
        for name,row in state['accepted'].items():
            spec=table[name]
            raw=z.read(name+'.lean');binary=z.read(name+'.olean')
            assert raw==(SOURCE/spec['source']).read_bytes() and sha(raw)==spec['sha256']
            if 'reused_original' in row:
                assert name in box and row['reused_original']==box[name]
                assert sha(binary)==box[name]['object_sha256']
            else:
                body=check_object(z,name,row,spec['sha256'],spec['theorems'],False)
                assert body['object_sha256']==sha(binary)
                for ext in ('.json','.log'):
                    (OUT/(name+ext)).write_bytes(z.read(name+ext))
            originals[name]=row
            verified[name]={'object_sha256':sha(binary),'source_sha256':sha(raw)}
            (OUT/(name+'.olean')).write_bytes(binary)
            for ext in ('.olean.private','.olean.server','.ir'):
                if name+ext in z.namelist():
                    (FORMAL/(name+ext)).write_bytes(z.read(name+ext))
                    (OUT/(name+ext)).write_bytes(z.read(name+ext))
    record('previous-native-objects.json',{'original':donor,'verified':verified})
    print('REUSED_PHYSICAL_NATIVE',json.dumps(verified,sort_keys=True),flush=True)
    return originals

def main():
    OUT.mkdir(exist_ok=True)
    marker=read(ROOT/'trigger'/WORKER/'notes/vega-uniform/regular-center/real-native-request.json')
    planfile=HERE/'real-native-plan.json'
    assert sha(planfile.read_bytes())==marker['plan_sha256']
    plan=read(planfile)
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/'control',text=True).strip()==marker['recipe_commit']
    shutil.copyfile(planfile,OUT/planfile.name)
    record('immutable-input.json',marker)
    for m in plan['modules']:
        st=(SOURCE/m['source']).read_bytes()
        assert sha(st)==m['sha256'] and Path(m['source']).name==m['name']+'.lean'
        assert re.findall(r'^#print axioms\s+([\w.]+)\s*$',st.decode(),re.M)==m['theorems']
        (OUT/(m['name']+'.lean')).write_bytes(st)
    public=ROOT/'evidence'/WORKER
    it=load('integrated_environment',public/'release/final/integrated.py')
    native=load('native_checker',public/'notes/vega-deletions/frontier/check_frontier.py')
    cachefile=SOURCE/'notes/vega-uniform/check_registered_ray.py'
    assert sha(cachefile.read_bytes())==plan['control']['cache_helper_sha256']
    assert sha(Path(__file__).read_bytes())==plan['control']['checker_sha256']
    cache=load('registered_cache',cachefile)
    native.OUT=OUT
    assert sha(Path(it.__file__).read_bytes())=='125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    runtime_file=SOURCE/'checks/native-runtime-preservation/restore_verified_runtime.py'
    assert sha(runtime_file.read_bytes())=='ada8b001dcb0a9ec00e4f39b109b3f9818fc7506b121ee7da47334d5b6ad87de'
    runtime=load('c00_verified_runtime',runtime_file)
    env=runtime.restore_verified_runtime(native,it)
    rt=read(OUT/'runtime.json')
    checks=plan['runtime']
    assert (rt['zip'],rt['sha256'],rt['runtime']['formal'],rt['runtime']['mathlib'])==(
        checks['artifact_id'],checks['zip_sha256'],checks['formal'],checks['mathlib'])
    assert sha((FORMAL/'H1Bridge.lean').read_bytes())==checks['registered_bridge_source_sha256']
    assert sha((FORMAL/'H1Bridge.olean').read_bytes())==checks['registered_bridge_object_sha256']
    restore_support(plan)
    restore_cuts(it,plan,marker)
    program=SOURCE/plan['numeric_program']
    assert sha(program.read_bytes())==plan['numeric_program_sha256']
    numerical=subprocess.check_output(['node',program,HERE/'RegularCenterKernel.lean',SOURCE/'notes/c00-sharpness/C00PrimitiveGuard.lean'])
    assert json.loads(numerical)==plan['numeric']
    (OUT/'real-policy-integer-control.json').write_bytes(numerical)
    boxes=optional_box(it,plan)
    reused=restore_predecessor(it,plan,boxes)
    imports={i for m in plan['modules'] for i in m['imports']}
    for name in plan['restored']:
        code=(FORMAL/(name+'.lean')).read_text()
        imports.update(re.findall(r'^import\s+([\w.]+)\s*$',code,re.M))
    supplements=cache.complete_mathlib(env,imports)
    accepted,errors={},{}
    ordered=sorted(plan['modules'],key=lambda m:m['group']!='cyclic')
    for m in ordered:
        name=m['name']
        missing=[i for i in m['imports'] if i in errors]
        if missing:
            errors[name]={'missing_predecessors':missing}
        elif name in reused:
            accepted[name]=reused[name]
            shutil.copyfile(FORMAL/(name+'.olean'),OUT/(name+'.olean'))
        else:
            shutil.copyfile(SOURCE/m['source'],FORMAL/(name+'.lean'))
            try:
                accepted[name]=native.compile_module(env,name,m['theorems'])
                shutil.copyfile(FORMAL/(name+'.olean'),OUT/(name+'.olean'))
            except (AssertionError,OSError,ValueError,RuntimeError,subprocess.SubprocessError) as exc:
                errors[name]={'diagnostic':repr(exc)}
                print(name,errors[name],flush=True)
                diagnostic=OUT/(name+'.log')
                if diagnostic.exists(): print('COMPLETE_NATIVE_DIAGNOSTIC',name,diagnostic.read_text(),flush=True)
        record('module-status.json',{'accepted':accepted,'errors':errors})
        for group,target in plan['targets'].items():
            if target not in m['theorems']:continue
            passed=name in accepted and target in accepted[name]['axioms']
            record(group+'-verdict.json',{'verified':passed,'theorem':target,'target_module':name,
                'group':group,'trigger_commit':os.environ['GITHUB_SHA'],'recipe_commit':marker['recipe_commit'],
                'cut_artifact':marker['artifact_id'],'cut_archive_sha256':marker['artifact_sha256'],
                'formal':checks['formal'],'mathlib':checks['mathlib'],'registered_bridge_olean':checks['registered_bridge_object_sha256'],
                'supplemented_mathlib':supplements,'modules':{m['name']:accepted[m['name']] for m in ordered
                    if m['group']==group and m['name'] in accepted},'errors':{m['name']:errors[m['name']] for m in ordered
                    if m['group']==group and m['name'] in errors}})
    for group in plan['targets']:
        verdict=read(OUT/(group+'-verdict.json'))
        print('ORIGINAL_PHYSICAL_VERDICT',group,json.dumps(verdict,sort_keys=True),flush=True)
    assert all(read(OUT/(group+'-verdict.json'))['verified'] for group in plan['targets']),errors

if __name__=='__main__':
    main()
