"""Check the original finite and physical support classifications from the accepted cyclic basis."""
from pathlib import Path
import hashlib, importlib.util, json, os, re, shutil, subprocess, zipfile

ROOT=Path(os.environ['GITHUB_WORKSPACE'])
WK=Path('research/math-fleet/workers/w113')
CENTRE=Path('notes/vega-uniform/cycle-envelope/five-cycle-homomorphisms')
HERE=Path(__file__).resolve().parent
PLAN=json.loads((HERE/'request.json').read_bytes())
PROOF=ROOT/'proof'/WK
FORMAL=ROOT/'formal'
OUT=ROOT/'hom-verdict'
def h(x): return hashlib.sha256(x).hexdigest()
def load(name,p):
    a=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(a);a.loader.exec_module(m);return m
def record(n,x): (OUT/n).write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def get(p):return subprocess.check_output(['gh','api','repos/tharunekam/math-work'+p])
def packet(spec):
    run=json.loads(get('/actions/runs/'+str(spec['run'])))
    assert run['head_sha']==spec['head'] and run['run_attempt']==1 and run['status']=='completed'
    art=json.loads(get('/actions/artifacts/'+str(spec['id'])))
    assert art['workflow_run']['id']==spec['run'] and art['workflow_run']['head_sha']==spec['head']
    assert art['digest']=='sha256:'+spec['sha256'] and art['size_in_bytes']==spec['bytes']
    data=get('/actions/artifacts/'+str(spec['id'])+'/zip')
    assert len(data)==spec['bytes'] and h(data)==spec['sha256']
    path=ROOT/(str(spec['id'])+'.zip');path.write_bytes(data);return path
def valid(p):
    z=zipfile.ZipFile(p)
    assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()));return z
def names(code):return re.findall(r'^#print\s+axioms\s+([\w.]+)\s*$',code.decode(),re.M)
def imports(code):return set(re.findall(r'^import\s+([\w.]+)\s*$',code.decode(),re.M))
def restore(port,z,n,val,rawimports,qualify=False):
    code=z.read(n+'.lean');targets=names(code)
    if qualify:
        assert n=='TubeWitnessReal' and set(targets)=={'sum_fin','original_neighbor','form_scaled','fits_real','cap_is_ray'}
        targets=['VegaCycleTubes.RealBridge.'+t for t in targets]
    result=port.check_object(z,n,val,h(code),targets,False)
    rawimports.update(imports(code))
    return result
def run():
    assert h(Path(__file__).read_bytes())==PLAN['driver']
    assert subprocess.check_output(['git','-C',str(ROOT/'proof'),'rev-parse','HEAD'],text=True).strip()==PLAN['source_commit']
    OUT.mkdir(exist_ok=True)
    ev=ROOT/'evidence'/WK
    nat=load('original_kernel',ev/'notes/vega-deletions/frontier/check_frontier.py')
    it=load('regional',ev/'release/final/integrated.py');nat.OUT=OUT
    loader=PROOF/'checks/native-runtime-preservation/restore_verified_runtime.py'
    assert h(loader.read_bytes())=='ada8b001dcb0a9ec00e4f39b109b3f9818fc7506b121ee7da47334d5b6ad87de'
    env=load('original_runtime',loader).restore_verified_runtime(nat,it)
    portpath=PROOF/'notes/vega-uniform/regular-center/check_real_minima.py'
    assert h(portpath.read_bytes())==PLAN['cyclic_checker']
    port=load('cyclic_original',portpath)
    oldpath=PROOF/'checks/original-ray-minimum/47652758048/15996190138-original.zip'
    assert h(oldpath.read_bytes())=='92576bc05c29097cb325d74c2cf9ecd29c7c734f875928d07259a770fc8530de'
    ray=valid(oldpath)
    prev=json.loads(ray.read('ray-modules.json'))['accepted']
    basis={};branches={};deps=set()
    for n in ('C00PrimitiveGuard','Transport','C5Polynomial'):
        basis[n]=restore(port,ray,n,prev[n],deps)
    pk=packet(PLAN['cyclic'])
    with valid(pk) as z:
        verdict=json.loads(z.read('cyclic-verdict.json'))
        assert verdict['verified'] and not verdict['errors'] and verdict['theorem']=='VegaCyclicFibres.Physical.original_balanced_minimum'
        assert set(verdict['modules'])=={'CyclicFibreKernel','BalancedFiveCollapse','CyclicFibrePhysical'}
        for n,v in verdict['modules'].items():basis[n]=restore(port,z,n,v,deps)
    pk.unlink()
    class TubePrefix:
        def read(self,key):return ray.read('tube/'+key)
    wrapper=TubePrefix();tube={}
    total=json.loads(ray.read('all-results.json'));assert total['tube_reused']==25
    for name in ray.namelist():
        if name.startswith('tube/') and name.endswith('.olean'):
            n=Path(name).stem;row=json.loads(wrapper.read(n+'.json'))
            tube[n]=restore(port,wrapper,n,row,deps,qualify=(n=='TubeWitnessReal'))
    assert len(tube)==25 and 'TubeOriginal' in tube and 'TubeProfiles' in tube and 'TubeScheduleCensus' in tube
    assert len(basis)==6
    record('original-substrates.json',{'cyclic_and_graph':basis,'tube':tube})
    ray.close()
    source={}; modules=PLAN['modules']; rows={x['module']:x for x in modules}
    for x in modules:
        n=x['module'];data=(PROOF/x['path']).read_bytes()
        assert h(data)==x['sha256'] and names(data)==x['theorems'] and sorted(imports(data))==x['imports']
        source[n]=data;deps.update(imports(data))
    predecessor = PLAN['predecessor']
    job = json.loads(get('/actions/jobs/' + str(predecessor['job'])))
    assert job['run_id'] == predecessor['run'] and job['conclusion'] == 'failure'
    previous_packet = packet(predecessor)
    accepted = {}
    reused = {}
    with valid(previous_packet) as z:
        previous = json.loads(z.read('sources.json'))
        assert previous['source'] == predecessor['source_commit']
        assert set(previous['accepted']) == {'TubeEveryCycle', 'HomObstructionCore'}
        assert set(previous['errors']) == {'HomSupportKernel', 'HomSupportOriginal', 'HomOriginalObstructions', 'HomAllSupports'}
        failed = z.read('HomSupportKernel.lean')
        needle = b'def verifies (r : Record) : Bool :='
        assert h(failed) == '8bb36a96e28695cc96d17b50cce3aff738cad7db64150f1f843d9ae6ec291c82'
        assert failed.count(needle) == 1 and source['HomSupportKernel'] == failed.replace(needle, b'noncomputable ' + needle)
        assert 'lean.dependsOnNoncomputable' in z.read('HomSupportKernel.log').decode()
        for n, value in previous['accepted'].items():
            assert z.read(n + '.lean') == source[n]
            reused[n] = restore(port, z, n, value, deps)
            accepted[n] = value
    previous_packet.unlink()
    record('reused-native-index.json', {'predecessor': predecessor, 'modules': reused})
    cache=load('original_mathlib',PROOF/'notes/vega-uniform/check_registered_ray.py')
    cache.complete_mathlib(env,deps)
    errors={}
    for row in modules:
        n = row['module']
        if n in reused:
            continue
        blocked=sorted(imports(source[n])&errors.keys())
        if blocked:errors[n]={'blocked':blocked}
        else:
            (FORMAL/(n+'.lean')).write_bytes(source[n]);(OUT/(n+'.lean')).write_bytes(source[n])
            try:
                result=nat.compile_module(env,n,row['theorems'])
                assert result['source_sha256']==row['sha256'] and result['exit']==0
                shutil.copyfile(FORMAL/(n+'.olean'),OUT/(n+'.olean'))
                accepted[n]=result
                print('ORIGINAL_NATIVE_SUPPORT',n,json.dumps(result,sort_keys=True),flush=True)
            except (AssertionError,RuntimeError,OSError,ValueError,subprocess.SubprocessError) as exc:
                errors[n]={'native_error':repr(exc)}
                log=OUT/(n+'.log')
                if log.exists():print('ACTUAL_NATIVE_DIAGNOSTIC',n,log.read_text(),flush=True)
        record('sources.json',{'accepted':accepted,'errors':errors,'source':PLAN['source_commit']})
    groups={'tube':['TubeEveryCycle'],'positive':['HomSupportKernel','HomSupportOriginal'],
            'classification':['HomObstructionCore','HomOriginalObstructions','HomAllSupports']}
    for group,ns in groups.items():
        state={'verified':all(n in accepted for n in ns),'modules':{n:accepted[n] for n in ns if n in accepted},
               'errors':{n:errors[n] for n in ns if n in errors},'proof_sources':PLAN['source_commit']}
        record(group+'-verdict.json',state)
    if errors:raise RuntimeError(str({n:('native' if 'native_error' in e else e) for n,e in errors.items()}))
if __name__=='__main__':run()
