"""Recheck repaired or previously blocked real modules on the original accepted policy basis."""
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
from restore_originals import recover, sha

ROOT=Path(os.environ['GITHUB_WORKSPACE'])
WK=Path('research/math-fleet/workers/w113')
HERE=Path(__file__).resolve().parent
OLD=ROOT/'baseline'/WK
NEW=ROOT/'proof'/WK
OUT=ROOT/'ray-minimum-retry-verdict'
FORMAL=ROOT/'formal'
NOTES=Path('notes/vega-uniform')
TRIGGER=ROOT/'trigger'/WK/NOTES/'original-ray-retry/immutable-request.json'

def read(p):
    return json.loads(p.read_bytes())

def record(name,value):
    (OUT/name).write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')

def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def rev(directory,*args):
    return subprocess.check_output(['git','-C',str(directory),'rev-parse',*args],text=True).strip()

def obtain_archive(it,plan):
    run=it.api('/actions/runs/'+str(plan['prior_run']))
    assert (run['head_sha'],run['head_branch'],run['path'],run['status'],run['conclusion'])==(
        plan['prior_head'],plan['branch'],plan['expected_workflow'],'completed','failure')
    registry=plan['source_archive']
    a=it.api('/actions/artifacts/'+str(registry['id']))
    assert not a['expired'] and a['workflow_run']['id']==run['id'] and a['workflow_run']['head_sha']==run['head_sha']
    assert (a['name'],a['digest'],a['size_in_bytes'])==(registry['name'],'sha256:'+registry['sha256'],registry['bytes'])
    dest=OUT/(str(a['id'])+'-original.zip')
    it.get_zip(a,dest)
    return dest

def bind_source(audit,plan,marker,prior,oldregistry):
    reg=copy.deepcopy(oldregistry)
    head=rev(ROOT/'proof','HEAD')
    assert head==marker['proof_commit'] and rev(ROOT/'baseline','HEAD')==plan['prior_head']
    reg['source_commit']=head
    reg['worker_tree']=rev(ROOT/'proof',head+':'+str(WK))
    changed=marker['repairs']
    assert set(changed)==set(plan['originating_repairs'])
    names={r['module'] for r in reg['modules']}
    external=set()
    for row in reg['modules']:
        p=NEW/row['source']
        raw=p.read_bytes()
        imports,decls=audit.directives(raw.decode())
        assert decls==row['theorems']
        if row['module'] in changed:
            item=changed[row['module']]
            assert item['source']==row['source'] and item['previous_sha256']==row['sha256']
            assert (len(raw),audit.blob(raw),sha(raw))==(item['bytes'],item['git_blob'],item['sha256'])
            assert sha(raw)!=row['sha256']
            assert item['imports']==imports and item['theorems']==decls
            row.update({k:item[k] for k in ('bytes','git_blob','sha256','imports')})
        else:
            audit.check_bytes(raw,row)
            assert imports==row['imports']
        external.update(i for i in imports if i not in names and i not in reg['dynamic_pivots']['modules'])
    new_external=external-set(reg['external_imports'])
    assert all(i.startswith('Mathlib.') for i in new_external)
    reg['external_imports']=sorted(external)
    for field in ('global_minimum_corollary','explicit_witness'):
        item=prior[field]
        raw=(NEW/item['source']).read_bytes()
        assert sha(raw)==item['sha256'] and audit.directives(raw.decode())[1]==item['theorems']
    for item in prior['data']:
        assert sha((OLD/item['source']).read_bytes())==item['sha256'],item['source']
    record('repaired-source-registry.json',reg)
    return reg

def main():
    OUT.mkdir(exist_ok=True)
    marker=read(TRIGGER)
    planfile=HERE/'plan.json'
    assert sha(planfile.read_bytes())==marker['plan_sha256']
    plan=read(planfile)
    assert rev(ROOT/'recipe','HEAD')==marker['recipe_commit']
    assert sha(Path(__file__).read_bytes())==plan['checker_sha256']
    assert sha((HERE/'restore_originals.py').read_bytes())==plan['restore_sha256']
    record('immutable-original-and-repairs.json',marker)
    shutil.copyfile(planfile,OUT/'retry-plan.json')
    baseline=OLD/NOTES
    orig_req=baseline/'original-minimum-request.json'
    orig_reg=baseline/'original-minimum-source-bindings.json'
    assert sha(orig_req.read_bytes())==plan['original_request_sha256']
    assert sha(orig_reg.read_bytes())==plan['original_registry_sha256']
    prior=read(orig_req)
    assert prior['source_registry_sha256']==plan['original_registry_sha256']
    native=load('native_checker',ROOT/'evidence'/WK/'notes/vega-deletions/frontier/check_frontier.py')
    it=load('registered_environment',ROOT/'evidence'/WK/'release/final/integrated.py')
    cache=load('old_cache',baseline/'check_registered_ray.py')
    audit=load('original_graph_audit',baseline/'verify_minimum_source_registry.py')
    assert sha(Path(audit.__file__).read_bytes())==plan['old_check_source_sha256']
    native.OUT=OUT
    reg=bind_source(audit,plan,marker,prior,read(orig_reg))
    packet=obtain_archive(it,plan)
    env=native.restore_runtime(it)
    record('native-search-paths.json',{k:env.get(k,'') for k in ('LEAN_PATH','LD_LIBRARY_PATH')})
    original=ROOT/'original'
    assert rev(original,'HEAD')==reg['original_runtime']['upstream_commit']
    graph=audit.audit(reg,lambda p:(NEW/p).read_bytes(),(NEW/reg['registered_bridge']['encoded']['source']).read_bytes(),
                      lambda p:(original/p).read_bytes(),ROOT)
    record('physical-graph-inputs.json',graph)
    passed,explicit,basis=recover(packet,plan,prior,FORMAL,OUT)
    for name in plan['retained_registered_modules']:
        row=next(r for r in reg['modules'] if r['module']==name)
        assert passed[name]['source_sha256']==row['sha256']
        assert (FORMAL/(name+'.lean')).read_bytes()==(NEW/row['source']).read_bytes()
    needed={i for row in reg['modules'] for i in row['imports']}
    extra=cache.complete_mathlib(env,needed)
    errors={}
    if explicit is None:
        item=prior['explicit_witness'];name='RayExplicitMinimum';path=NEW/item['source']
        shutil.copyfile(path,FORMAL/path.name)
        shutil.copyfile(path,OUT/path.name)
        try:
            info=native.compile_module(env,name,item['theorems'])
            shutil.copyfile(FORMAL/(name+'.olean'),OUT/(name+'.olean'))
            record('explicit-original-half.json',{'module':info,'weight_denominator':82,'mass_numerator':41,
                'unordered_edge_numerator':82,'parameter':'26/41','capacity_object_sha256':passed['C00PrimitiveGuard']['olean_sha256']})
        except (OSError,RuntimeError,ValueError,subprocess.SubprocessError) as exc:
            errors[name]={'diagnostic':repr(exc)}
    retained=set(passed)
    for row in reg['modules']:
        n=row['module']
        if n in retained:continue
        src=NEW/row['source']
        shutil.copyfile(src,OUT/src.name)
        missing=[i for i in row['imports'] if i in errors]
        if missing:
            errors[n]={'failed_prerequisites':missing}
        else:
            shutil.copyfile(src,FORMAL/src.name)
            try:
                passed[n]=native.compile_module(env,n,row['theorems'])
                shutil.copyfile(FORMAL/(n+'.olean'),OUT/(n+'.olean'))
            except (OSError,RuntimeError,ValueError,subprocess.SubprocessError) as exc:
                errors[n]={'diagnostic':repr(exc)}
                print('NATIVE_DIAGNOSTIC',n,repr(exc),flush=True)
        record('modules.json',{'accepted':passed,'errors':errors,'original_modules_reused':sorted(retained)})
    if 'RayOriginalMinimum' in passed:
        assert plan['source_ledger_result'] in passed['RayOriginalMinimum']['axioms']
        record('accepted-original-minimum.json',{'native_exit':0,'workflow_commit':os.environ['GITHUB_SHA'],
            'source_commit':marker['proof_commit'],'recipe_commit':marker['recipe_commit'],
            'original_artifact':plan['source_archive'],'theorem':plan['source_ledger_result'],
            'registered_source_sha256':reg['registered_source_sha256'],'registered_object_sha256':reg['registered_object_sha256'],
            'formal':reg['formal'],'mathlib':reg['mathlib'],'supplemented':extra,'modules':passed,
            'verified_policy_roots':basis['root_objects'],'distinct_policies':basis['distinct_policies']})
        item=prior['global_minimum_corollary']
        src=NEW/item['source'];n='RayUniqueMinimum'
        shutil.copyfile(src,FORMAL/src.name)
        shutil.copyfile(src,OUT/src.name)
        try:
            sub=native.compile_module(env,n,item['theorems'])
            shutil.copyfile(FORMAL/(n+'.olean'),OUT/(n+'.olean'))
            record('accepted-unique-global-minimum.json',{'native_exit':0,'workflow_commit':os.environ['GITHUB_SHA'],
                'parameter':'26/41','least_unordered_energy':'1/82','graph_input_sha256':reg['registered_object_sha256'],
                'exact_path_object_sha256':passed['RayOriginalMinimum']['olean_sha256'],'module':sub})
        except (OSError,RuntimeError,ValueError,subprocess.SubprocessError) as exc:
            errors[n]={'diagnostic':repr(exc)}
            print('NATIVE_DIAGNOSTIC',n,repr(exc),flush=True)
    record('modules.json',{'accepted':passed,'errors':errors,'original_modules_reused':sorted(retained)})
    if errors:raise RuntimeError('native diagnostics for '+', '.join(errors))

if __name__=='__main__':
    main()
