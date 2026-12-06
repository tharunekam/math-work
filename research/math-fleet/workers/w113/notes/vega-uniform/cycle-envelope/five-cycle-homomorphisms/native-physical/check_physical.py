"""Check the original weighted five-cycle and Andrasfai support implications."""
from pathlib import Path
import hashlib, importlib.util, json, os, re, shutil, subprocess, zipfile
ROOT=Path(os.environ['GITHUB_WORKSPACE'])
WORK=Path('research/math-fleet/workers/w113')
E=ROOT/'evidence'/WORK
PROOF=ROOT/'proof'/WORK
FORMAL=ROOT/'formal'
OUT=ROOT/'hom-physical-verdict'
PLACE='notes/vega-uniform/cycle-envelope/five-cycle-homomorphisms'
HERE=Path(__file__).resolve().parent
PLAN=json.loads((HERE/'plan.json').read_bytes())
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    result=importlib.util.module_from_spec(spec);spec.loader.exec_module(result);return result
def sha(data):return hashlib.sha256(data).hexdigest()
def save(name,x):(OUT/name).write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')
def git(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
def native_spec(source):
    code=source.decode()
    return {'sha256':sha(source),'imports':sorted(set(re.findall(r'^import\s+([\w.]+)\s*$',code,re.M))),
           'theorems':re.findall(r'^#print\s+axioms\s+([\w.]+)\s*$',code,re.M)}
def real_f3(z,tools):
    v=json.loads(z.read('F3-native-verdict.json'))
    assert v['head']==PLAN['F3']['head'] and v['formal']==PLAN['formal'] and v['mathlib']==PLAN['mathlib']
    assert PLAN['lean'] in v['lean'] and v['portable_original_object_reused']
    assert sha(z.read('C00PrimitiveGuard.olean'))==v['original_graph_object']
    assert sha((FORMAL/'C00PrimitiveGuard.olean').read_bytes())==v['original_graph_object']
    result={}
    for n,spec in PLAN['f3_modules'].items():
        row=v['modules'][n];src,obj,logs=[z.read(n+ext) for ext in ('.lean','.olean','.log')]
        assert row['exit']==0 and row['source_sha256']==spec['sha256']==sha(src)
        assert row['stdout_sha256']==sha(logs) and row['olean_sha256']==sha(obj)==spec['original_object']
        assert set(row['axioms'])==set(spec['theorems']) and b'sorryAx' not in logs
        for t,ax in row['axioms'].items():
            prefix=re.escape(t)+r"'? "
            match=re.search(prefix+r'depends on axioms:\s*\[([^\]]*)\]',logs.decode(),re.S)
            if match:a=sorted(x.strip() for x in match[1].split(',') if x.strip())
            else:
                assert re.search(prefix+r'does not depend on any axioms',logs.decode());a=[]
            assert a==sorted(ax) and set(a)<=tools.ALLOWED
        (FORMAL/(n+'.lean')).write_bytes(src);(FORMAL/(n+'.olean')).write_bytes(obj)
        result[n]=row
    return result
def main():
    marker=json.loads((HERE/'request.json').read_bytes())
    assert sha(Path(__file__).read_bytes())==marker['driver'] and sha((HERE/'plan.json').read_bytes())==marker['plan']
    assert git(ROOT/'proof')==PLAN['source_commit']
    OUT.mkdir(exist_ok=True)
    helpers=PROOF/PLACE/'native-original'
    shared=load('support_verifier',helpers/'check_support.py')
    assert sha((helpers/'check_support.py').read_bytes())==PLAN['support_driver']
    native=load('original_kernel',E/'notes/vega-deletions/frontier/check_frontier.py');native.OUT=OUT
    it=load('regional',E/'release/final/integrated.py')
    loader=PROOF/'checks/native-runtime-preservation/restore_verified_runtime.py'
    assert sha(loader.read_bytes())==PLAN['loader']
    env=load('verified_runtime',loader).restore_verified_runtime(native,it)
    checker=PROOF/'notes/vega-uniform/regular-center/check_real_minima.py'
    assert sha(checker.read_bytes())==shared.PLAN['cyclic_checker']
    port=load('object_validator',checker)
    original=PROOF/'checks/original-ray-minimum/47652758048/15996190138-original.zip'
    assert sha(original.read_bytes())==PLAN['ray_zip']
    basis={};imports=set();status={};failed={}
    def keep(z,n,row,spec):
        code=z.read(n+'.lean');info=native_spec(code)
        assert all(info[k]==spec[k] for k in ('sha256','theorems'))
        imports.update(info['imports']);basis[n]=port.check_object(z,n,row,spec['sha256'],spec['theorems'],False)
    with shared.valid(original) as z:
        rows=json.loads(z.read('ray-modules.json'))['accepted']
        for n,spec in PLAN['ray_modules'].items():keep(z,n,rows[n],spec)
    with shared.valid(shared.packet(shared.PLAN['cyclic'])) as z:
        rows=json.loads(z.read('cyclic-verdict.json'))
        assert rows['verified'] and not rows['errors']
        for n,spec in PLAN['cyclic_modules'].items():keep(z,n,rows['modules'][n],spec)
    with shared.valid(shared.packet(PLAN['F3'])) as z:basis.update(real_f3(z,port))
    selected=marker['modules']
    assert selected and set(selected)<=set(PLAN['modules'])
    assert selected==[n for n in PLAN['order'] if n in selected]
    for prefix,rec in (('weighted','module-status.json'),('support','sources.json')):
        if prefix=='support' and 'HomOriginalSharp' not in selected:continue
        donor=marker[prefix]
        assert (donor['run'],donor['head'])==(PLAN[prefix]['run'],PLAN[prefix]['head'])
        with shared.valid(shared.packet(donor)) as z:
            rows=json.loads(z.read(rec))['accepted']
            want=PLAN[prefix+'_modules']
            if prefix=='weighted' and 'HomOriginalSharp' not in selected:want={'GeneralFibreLift':want['GeneralFibreLift']}
            for n,spec in want.items():keep(z,n,rows[n],spec)
    if 'CycleHomLift' not in selected:
        prior=marker['physical_basis']
        run=json.loads(shared.get('/actions/runs/'+str(prior['run'])))
        assert run['path']=='.github/workflows/w113-original-physical-hom.yml'
        assert run['head_branch']=='research/math-fleet/w113' and run['head_sha']==prior['head']
        with shared.valid(shared.packet(prior)) as z:
            previous=json.loads(z.read('CycleHomLift-verdict.json'))
            assert previous['verified'] and previous['source_commit']==PLAN['source_commit']
            keep(z,'CycleHomLift',previous['native'],PLAN['modules']['CycleHomLift'])
    save('verified-inputs.json',{'objects':basis,'producer_sources':marker})
    for n in selected:
        row=PLAN['modules'][n];data=(PROOF/row['path']).read_bytes()
        assert all(native_spec(data)[k]==row[k] for k in ('sha256','imports','theorems'))
        imports.update(row['imports'])
        (FORMAL/(n+'.lean')).write_bytes(data);(OUT/(n+'.lean')).write_bytes(data)
    cache=load('pinned_cache',PROOF/'notes/vega-uniform/check_registered_ray.py');cache.complete_mathlib(env,imports)
    for n in selected:
        row=PLAN['modules'][n];blocked=sorted(set(row['imports'])&failed.keys())
        if blocked:failed[n]={'blocked':blocked}
        else:
            try:
                entry=native.compile_module(env,n,row['theorems'])
                assert entry['source_sha256']==row['sha256']
                shutil.copyfile(FORMAL/(n+'.olean'),OUT/(n+'.olean'))
                status[n]=entry
                print('ORIGINAL_PHYSICAL',n,json.dumps(entry,sort_keys=True),flush=True)
            except (AssertionError,RuntimeError,OSError,ValueError,subprocess.SubprocessError) as e:
                failed[n]={'error':repr(e)}
                p=OUT/(n+'.log')
                if p.exists():print('ORIGINAL_DIAGNOSTIC',n,p.read_text(),flush=True)
        save('module-status.json',{'accepted':status,'failed':failed})
    for n in selected:
        save(n+'-verdict.json',{'verified':n in status,'native':status.get(n),'failure':failed.get(n),'source_commit':PLAN['source_commit']})
    assert not failed,failed
if __name__=='__main__':main()
