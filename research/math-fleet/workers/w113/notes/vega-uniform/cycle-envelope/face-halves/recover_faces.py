"""Recover 114 original accepted native objects and check their four real consumers."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import zipfile

ROOT = Path(os.environ['GITHUB_WORKSPACE'])
WORKER = Path('research/math-fleet/workers/w113')
PART = Path('notes/vega-uniform/cycle-envelope/face-halves')
HERE = Path(__file__).resolve().parent
CONTROL = ROOT / 'control' / WORKER
FORMAL = ROOT / 'formal'
OUT = ROOT / 'sparse-face-verdict'
ORIGINAL = '138fc632ad1e9f3eaefcc2527a9cacfbc736cb0c'
ART = 15954934425
DIGEST = 'd81edd6f7071aee4ec2286ab3b9f778ded8d214a65d7521a8613f3bec3723cb9'
REGISTRY = '5bda025a3ac90d147e3ce547b5845b2a4d231c9be589187fa7635ea56e15fbfa'
ORDER = ['BilinearTransfer','GraphBilinearTransfer','FaceHalfPhysical','FaceHalfComplete']
AXIOMS = {'propext','Quot.sound','Classical.choice'}


def read(path):
    return json.loads(path.read_bytes())


def digest(data):
    return hashlib.sha256(data).hexdigest()


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def recover_objects(z, registry, generated):
    report = json.loads(z.read('modules.json'))
    accepted = report['accepted']
    sources = registry['native_sources']
    assert set(report['errors']) == set(ORDER)
    assert 'diagnostic' in report['errors']['BilinearTransfer']
    assert len(accepted) == 114 and set(accepted) == (set(sources) | set(generated)) - set(ORDER)
    assert digest(z.read('sparse-face-registry.json')) == REGISTRY
    for name, receipt in accepted.items():
        source = z.read(name + '.lean')
        expected = generated[name]['sha256'] if name in generated else registry['files'][sources[name]]['sha256']
        assert digest(source) == expected == receipt['source_sha256'], name
        obj = z.read(name + '.olean')
        log = z.read(name + '.log')
        assert receipt['exit'] == 0 and digest(obj) == receipt['olean_sha256'], name
        assert digest(log) == receipt['stdout_sha256'], name
        assert all(set(ax) <= AXIOMS for ax in receipt['axioms'].values()), name
        assert json.loads(z.read(name + '.json')) == receipt, name
        for suffix, raw in [('lean',source),('olean',obj),('log',log),('json',z.read(name + '.json'))]:
            file = name + '.' + suffix
            (OUT / file).write_bytes(raw)
            if suffix in ('lean','olean'):
                (FORMAL / file).write_bytes(raw)
    original_trace = z.read('original-integer-check.json')
    assert original_trace == (CONTROL / PART.parent / 'face-half-replay.json').read_bytes()
    (OUT / 'original-integer-check.json').write_bytes(original_trace)
    (OUT / 'first-BilinearTransfer.log').write_bytes(z.read('BilinearTransfer.log'))
    return accepted


def main():
    OUT.mkdir()
    original = module('original_faces', CONTROL / PART / 'check_faces.py')
    rt = original.rt
    request = read(HERE / 'sparse-face-recovery-request.json')
    assert request['original_head'] == ORIGINAL and request['original_zip_sha256'] == DIGEST
    assert request['result'] == original.TARGET
    registry_path = CONTROL / PART / 'sparse-face-registry.json'
    assert digest(registry_path.read_bytes()) == REGISTRY
    registry = read(registry_path)
    original.check_tree(registry['files'])
    shutil.copyfile(registry_path,OUT / registry_path.name)
    generated = read(CONTROL / PART / 'face-source-index.json')
    assert len(generated) == 111
    it = module('regional_runtime', ROOT / 'evidence' / WORKER / 'release/final/integrated.py')
    native = module('native_original_checker', ROOT / 'evidence' / WORKER / 'notes/vega-deletions/frontier/check_frontier.py')
    assert native.sha(Path(it.__file__)) == '125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    native.OUT = OUT
    env = native.restore_runtime(it)
    original_req = read(CONTROL / PART / 'sparse-face-request.json')
    assert it.FORMAL_REV == original_req['formal'] and rt.MATHLIB == it.MATHLIB == original_req['mathlib']
    assert native.sha(FORMAL / 'H1Bridge.lean') == original_req['registered_source_sha256']
    assert native.sha(FORMAL / 'H1Bridge.olean') == original_req['registered_object_sha256']
    original.original_objects(registry)

    art = it.api('/actions/artifacts/' + str(ART))
    assert art['id'] == ART and art['workflow_run']['head_sha'] == ORIGINAL
    assert art['workflow_run']['id'] == 47552568543 and art['size_in_bytes'] == 7121695
    assert art['digest'] == 'sha256:' + DIGEST and not art['expired']
    archive = ROOT / 'original-two-pentagon-faces.zip'
    it.get_zip(art,archive)
    assert native.sha(archive) == DIGEST
    with zipfile.ZipFile(archive) as z:
        assert len(set(z.namelist())) == len(z.namelist())
        accepted = recover_objects(z, registry, generated)
    recovered = dict(accepted)

    repairs = request['corrected_sources']
    assert 'BilinearTransfer' in repairs and set(repairs) <= set(ORDER)
    pending = {}
    for name in ORDER:
        path = registry['native_sources'][name]
        source = CONTROL / path
        if name in repairs:
            fix = repairs[name]
            assert fix['original_sha256'] == native.sha(source)
            source = ROOT / 'repair' / WORKER / fix['path']
            assert native.sha(source) == fix['corrected_sha256']
            assert fix['corrected_sha256'] != fix['original_sha256']
        assert source.name == name + '.lean'
        text = source.read_text()
        assert not re.search(r'\b(?:sorry|admit|axiom)\b',text)
        imports = re.findall(r'^import\s+(\S+)\s*$',text,re.M)
        decls = re.findall(r'^#print axioms ([\w.]+)\s*$',text,re.M)
        pending[name] = (source,imports,decls)
    inherited = {imp for name in recovered for imp in re.findall(
        r'^import\s+(\S+)\s*
    for name,(source,imports,decls) in pending.items():
        assert all(imp in accepted or imp not in ORDER for imp in imports), name
        shutil.copyfile(source, FORMAL / source.name)
        entry = native.compile_module(env,name,decls)
        shutil.copyfile(FORMAL / (name + '.olean'),OUT / (name + '.olean'))
        accepted[name] = entry
        original.write_json(OUT / 'modules.json',{'accepted':accepted,'errors':{}})
        print(name,'ACCEPTED',entry['olean_sha256'],flush=True)

    final = accepted['FaceHalfComplete']
    assert original.TARGET in final['axioms'] and len(accepted) == 118
    original.write_json(OUT / 'accepted-every-original-two-pentagon-face.json',{
        'native_exit':0,'theorem':original.TARGET,'workflow_commit':os.environ['GITHUB_SHA'],
        'original_run':47552568543,'original_head':ORIGINAL,'original_zip_sha256':DIGEST,
        'original_bridge_object':native.BRIDGE,'formal':it.FORMAL_REV,'mathlib':rt.MATHLIB,
        'source_registry_sha256':REGISTRY,'modules':len(accepted),'recovered':len(recovered),
        'rechecked':list(pending),'corrections':repairs,'supplements':supplements,
        'unordered_faces':2145,'typed_diagonals':66,'subtriangles_on_distinct_faces':2147,
        'independent_exact_computation':read(OUT / 'original-integer-check.json'),'native_root':final})
    print(original.TARGET,final['axioms'][original.TARGET],flush=True)


if __name__ == '__main__':
    main()
,(FORMAL / (name + '.lean')).read_text(),re.M)}
    needed = {imp for _,imports,_ in pending.values() for imp in imports}
    supplements = rt.complete_mathlib(env,needed | inherited)
    for name,(source,imports,decls) in pending.items():
        assert all(imp in accepted or imp not in ORDER for imp in imports), name
        shutil.copyfile(source, FORMAL / source.name)
        entry = native.compile_module(env,name,decls)
        shutil.copyfile(FORMAL / (name + '.olean'),OUT / (name + '.olean'))
        accepted[name] = entry
        original.write_json(OUT / 'modules.json',{'accepted':accepted,'errors':{}})
        print(name,'ACCEPTED',entry['olean_sha256'],flush=True)

    final = accepted['FaceHalfComplete']
    assert original.TARGET in final['axioms'] and len(accepted) == 118
    original.write_json(OUT / 'accepted-every-original-two-pentagon-face.json',{
        'native_exit':0,'theorem':original.TARGET,'workflow_commit':os.environ['GITHUB_SHA'],
        'original_run':47552568543,'original_head':ORIGINAL,'original_zip_sha256':DIGEST,
        'original_bridge_object':native.BRIDGE,'formal':it.FORMAL_REV,'mathlib':rt.MATHLIB,
        'source_registry_sha256':REGISTRY,'modules':len(accepted),'recovered':len(recovered),
        'rechecked':list(pending),'corrections':repairs,'supplements':supplements,
        'unordered_faces':2145,'typed_diagonals':66,'subtriangles_on_distinct_faces':2147,
        'independent_exact_computation':read(OUT / 'original-integer-check.json'),'native_root':final})
    print(original.TARGET,final['axioms'][original.TARGET],flush=True)


if __name__ == '__main__':
    main()
