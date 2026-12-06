"""Check the three-pentagon theorem using the original two-pentagon proof objects."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
FAMILY = HERE.parent
sys.path.insert(0, str(FAMILY.parent))
import check_registered_ray as rt

OUT = rt.ROOT / 'three-pentagon-verdict'
TARGET = 'VegaThreePentagons.Physical.every_three_pentagon_face'
TWO_TARGET = 'VegaFaceHalves.Physical.every_two_pentagon_face'
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')

def call(args, **kw):
    return subprocess.run(args, check=True, **kw)

def restore_two(archive_path, spec, old_registry, generated_index):
    name_to_sha = {n: obj['sha256'] for n, obj in generated_index.items()}
    repairs = spec['corrected_sources']
    for name, relative in old_registry['native_sources'].items():
        expected = old_registry['files'][relative]['sha256']
        if name in repairs:
            correction = repairs[name]
            assert correction['original_sha256'] == expected
            expected = correction['corrected_sha256']
            assert sha((rt.SOURCE / correction['path']).read_bytes()) == expected
        name_to_sha[name] = expected
    with zipfile.ZipFile(archive_path) as source:
        names = source.namelist()
        assert len(names) == len(set(names)), 'Duplicate ZIP member'
        root = json.loads(source.read('accepted-every-original-two-pentagon-face.json'))
        by_module = json.loads(source.read('modules.json'))
        assert root['workflow_commit'] == spec['producer_head'] and root['native_exit'] == 0
        assert root['original_bridge_object'] == spec['bridge'] and root['theorem'] == TWO_TARGET
        assert root['source_registry_sha256'] == spec['registry_sha256']
        assert root['formal'] == spec['formal'] and root['mathlib'] == spec['mathlib']
        assert not by_module['errors'] and set(by_module['accepted']) == set(name_to_sha)
        assert root['original_run'] == 47552568543 and root['recovered'] == 114
        assert root['original_zip_sha256'] == 'd81edd6f7071aee4ec2286ab3b9f778ded8d214a65d7521a8613f3bec3723cb9'
        assert root['corrections'] == repairs and set(repairs) <= set(root['rechecked'])
        assert root['native_root'] == by_module['accepted']['FaceHalfComplete']
        assert TWO_TARGET in root['native_root']['axioms']
        restored = {}
        for name, expected in name_to_sha.items():
            source_bytes = source.read(name + '.lean')
            obj = source.read(name + '.olean')
            log = source.read(name + '.log')
            record = json.loads(source.read(name + '.json'))
            assert by_module['accepted'][name] == record and record['exit'] == 0, name
            assert sha(source_bytes) == expected == record['source_sha256'], name
            assert sha(obj) == record['olean_sha256'] and sha(log) == record['stdout_sha256'], name
            assert all(set(values) <= STANDARD_AXIOMS for values in record['axioms'].values()), name
            (rt.FORMAL / (name+'.lean')).write_bytes(source_bytes)
            (rt.FORMAL / (name+'.olean')).write_bytes(obj)
            restored[name] = {'source_sha256': expected, 'object_sha256': sha(obj), 'object_bytes': len(obj)}
        assert root['modules'] == len(restored)
        write(OUT / 'two-pentagon-originals.json', restored)
    return set(restored)

def request_zip(spec):
    env = dict(os.environ)
    base = 'repos/tharunekam/math-work'
    run = json.loads(subprocess.check_output(['gh','api',f"{base}/actions/runs/{spec['producer_run']}"],env=env))
    assert run['head_sha'] == spec['producer_head'] and run['conclusion'] == 'success'
    meta = json.loads(subprocess.check_output(['gh','api',f"{base}/actions/artifacts/{spec['artifact_id']}"],env=env))
    assert meta['workflow_run']['id'] == spec['producer_run']
    assert meta['workflow_run']['head_sha'] == spec['producer_head']
    assert meta['name'] == 'w113-recovered-pentagon-sparse-halves-' + spec['producer_head']
    assert meta['digest'] == 'sha256:' + spec['zip_sha256'] and not meta['expired']
    path = rt.ROOT / 'accepted-two-pentagons.zip'
    with path.open('wb') as out:
        call(['gh','api',f"{base}/actions/artifacts/{spec['artifact_id']}/zip"],stdout=out,env=env)
    with path.open('rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest() == spec['zip_sha256']
    assert path.stat().st_size == meta['size_in_bytes']
    return path

def main():
    OUT.mkdir()
    req = read(HERE / 'three-pentagon-native-request.json')
    spec = req['original_two_pentagons']
    assert req['result'] == TARGET and spec['mathlib'] == rt.MATHLIB
    registry_path = HERE / 'three-native-sources.json'
    assert sha(registry_path.read_bytes()) == req['source_registry_sha256']
    registry = read(registry_path)
    two = rt.module('two_original_faces', FAMILY / 'face-halves/check_faces.py')
    two.check_tree(registry['files'])
    two_reg_path = FAMILY / 'face-halves/sparse-face-registry.json'
    assert sha(two_reg_path.read_bytes()) == spec['registry_sha256']
    two_registry = read(two_reg_path)
    repairs = spec['corrected_sources']
    assert 'BilinearTransfer' in repairs and set(repairs) <= set(two_registry['native_sources'])
    changed = {two_registry['native_sources'][name] for name in repairs}
    two.check_tree({p: data for p, data in two_registry['files'].items() if p not in changed})
    original_guard = rt.SOURCE / two_registry['original_sources']['C00PrimitiveGuard']
    exact = subprocess.check_output(['node', HERE/'verify_tetrahedra.mjs', original_guard])
    assert json.loads(exact) == read(HERE/'registry.json')['counts']
    (OUT/'finite-certificate.json').write_bytes(exact)
    generated = rt.ROOT / 'three-pentagon-generated'
    call(['node',HERE/'emit_three_pentagons.mjs',FAMILY/'face-half-selectors.json',generated])
    manifest = read(HERE/'lean-source-index.json')['modules']
    assert len(manifest) == 603
    assert (generated/'lean-source-index.json').read_bytes() == (HERE/'lean-source-index.json').read_bytes()
    integration = rt.module('regional_integration',rt.ROOT/'evidence'/rt.WORKER/'release/final/integrated.py')
    native = rt.module('verified_compiler',rt.ROOT/'evidence'/rt.WORKER/'notes/vega-deletions/frontier/check_frontier.py')
    assert native.sha(Path(integration.__file__)) == '125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    assert integration.FORMAL_REV == spec['formal'] and integration.MATHLIB == spec['mathlib']
    native.OUT = OUT
    helper = rt.SOURCE / 'checks/native-runtime-preservation/restore_verified_runtime.py'
    assert native.sha(helper) == 'ada8b001dcb0a9ec00e4f39b109b3f9818fc7506b121ee7da47334d5b6ad87de'
    env = rt.module('original_preserved_runtime', helper).restore_verified_runtime(native, integration)
    runtime = read(OUT/'runtime.json')
    assert runtime['zip'] == spec['original_runtime']['artifact_id']
    assert runtime['sha256'] == spec['original_runtime']['zip_sha256']
    assert spec['original_runtime']['lean_revision'] in runtime['runtime']['lean']
    assert sha((rt.FORMAL/'H1Bridge.lean').read_bytes()) == spec['bridge_source']
    assert sha((rt.FORMAL/'H1Bridge.olean').read_bytes()) == spec['bridge']
    two.OUT = OUT
    two.original_objects(two_registry)
    cached = restore_two(request_zip(spec),spec,two_registry,read(FAMILY/'face-halves/face-source-index.json'))
    sources = {name:generated/(name+'.lean') for name in manifest}
    for name,path in sources.items():
        assert sha(path.read_bytes()) == manifest[name]['sha256']
    for name,path in registry['primary'].items():
        sources[name] = rt.SOURCE/path
    texts = {name:p.read_text() for name,p in sources.items()}
    imports = {name:set(re.findall(r'^import\s+(\S+)\s*$',s,re.M)) for name,s in texts.items()}
    needed = set().union(*imports.values())
    allowed = set(sources) | cached | set(two_registry['original_sources']) | {'H1Bridge'}
    assert all(k in allowed or k.startswith(('Batteries.','Mathlib.','Init.','Std.')) for k in needed)
    inherited = {imp for name in cached for imp in re.findall(r'^import\s+(\S+)\s*$',(rt.FORMAL/(name+'.lean')).read_text(),re.M)}
    rt.complete_mathlib(env, needed | inherited)
    for name,p in sources.items():
        assert not re.search(r'\b(?:sorry|admit|axiom)\b',texts[name])
        shutil.copyfile(p,rt.FORMAL/(name+'.lean'))
    accepted,errors={},{}
    pending=set(sources)
    def check(name):
        try:
            selected=re.findall(r'^#print axioms ([\w.]+)\s*$',texts[name],re.M)
            record=native.compile_module(env,name,selected)
            shutil.copyfile(rt.FORMAL/(name+'.olean'),OUT/(name+'.olean'))
            return name,record,None
        except (RuntimeError,ValueError,OSError,subprocess.SubprocessError) as error:
            return name,None,str(error)
    while pending:
        level=sorted(n for n in pending if not imports[n].intersection(pending))
        assert level,'Cyclic source imports'
        runnable=[]
        for n in level:
            blocked=sorted(imports[n].intersection(errors))
            if blocked: errors[n]={'failed_prerequisites':blocked}
            else: runnable.append(n)
        with ThreadPoolExecutor(max_workers=2) as pool:
            for name,record,error in pool.map(check,runnable):
                if error is None: accepted[name]=record
                else: errors[name]={'diagnostic':error}
                print(name,'accepted' if error is None else 'failed',flush=True)
        pending.difference_update(level)
        write(OUT/'modules.json',{'accepted':accepted,'errors':errors})
    if errors: raise RuntimeError(f'{len(errors)} failed or blocked modules')
    assert TARGET in accepted['ThreePhysicalComplete']['axioms']
    assert len(accepted) == len(sources)
    write(OUT/'full-three-pentagon-verdict.json',{'exit':0,'theorem':TARGET,'commit':os.environ['GITHUB_SHA'],
        'original_two_run':spec['producer_run'],'original_two_zip':spec['zip_sha256'],'original_physical_bridge':spec['bridge'],
        'source_registry_sha256':req['source_registry_sha256'],'finite_cover':json.loads(exact),
        'prior_compiled_modules':len(cached),'new_compiled_modules':len(accepted),'root':accepted['ThreePhysicalComplete']})

if __name__=='__main__':
    main()
