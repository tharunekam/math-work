"""Check the full typed invariant partition and its four original physical leaf lemmas."""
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
sys.path.insert(0,str(HERE.parent))
import check_registered_ray as rt

OUT = rt.ROOT / 'invariant-physical-verdict'
AXIOMS = {'Classical.choice','Quot.sound','propext'}


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    path.write_text(json.dumps(value,indent=2,sort_keys=True) + '\n')


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def imports(text):
    return re.findall(r'^import\s+(\S+)\s*$',text,re.M)


def targets(text):
    return re.findall(r'^#print axioms ([\w.]+)\s*$',text,re.M)


def original_inputs(it, native, request):
    spec = request['original_tubes']
    art = it.api('/actions/artifacts/' + str(spec['id']))
    assert art['workflow_run']['id'] == spec['run'] and art['workflow_run']['head_sha'] == spec['head']
    assert art['digest'] == 'sha256:' + spec['sha256'] and not art['expired']
    assert art['size_in_bytes'] == spec['bytes'] and art['name'] == 'w113-original-cycle-tubes-' + spec['head']
    archive = rt.ROOT / 'returned-original-tubes.zip'
    it.get_zip(art,archive)
    assert native.sha(archive) == spec['sha256']
    out = {}
    with zipfile.ZipFile(archive) as z:
        assert len(z.namelist()) == len(set(z.namelist()))
        table = json.loads(z.read('modules.json'))
        assert len(table['accepted']) == 25 and set(table['errors']) == {'TubeEveryCycle'}
        for binding in spec['modules']:
            name = binding['module']
            rec = table['accepted'][name]
            assert rec == json.loads(z.read(name + '.json')) and rec['exit'] == 0, name
            assert set(rec['axioms']) == set(binding['theorems']), name
            assert all(set(ax) <= AXIOMS for ax in rec['axioms'].values()), name
            src = z.read(name + '.lean')
            obj = z.read(name + '.olean')
            assert src == (rt.SOURCE / binding['source']).read_bytes(), name
            assert digest(src) == binding['sha256'] == rec['source_sha256'], name
            assert digest(obj) == rec['olean_sha256'], name
            assert digest(z.read(name + '.log')) == rec['stdout_sha256'], name
            (rt.FORMAL / (name + '.lean')).write_bytes(src)
            (rt.FORMAL / (name + '.olean')).write_bytes(obj)
            out[name] = rec
    save(OUT / 'original-native-inputs.json',out)
    return out


def main():
    OUT.mkdir()
    reqpath = HERE / 'physical-native-request.json'
    req = read(reqpath)
    shutil.copyfile(reqpath,OUT / reqpath.name)
    generated = rt.ROOT / 'invariant-generated'
    raw = subprocess.check_output(['node',HERE / 'emit_invariant_partition.mjs',generated])
    (OUT / 'generated-partition.json').write_bytes(raw)
    finite = json.loads(raw)
    assert finite['typedNodes'] == 5833 and finite['exactBranches'] == 2916
    assert finite['closedLeafComparisons'] == 2917 and finite['shards'] == 61
    original = read(HERE / 'native-partition-registry.json')
    assert digest((HERE / 'native-partition-registry.json').read_bytes()) == req['partition_registry_sha256']
    assert finite['traceSha256'] == original['subdivision_sha256'] == req['trace_sha256']
    for program, output in [('check_invariant_weights.mjs','invariant-finite-replay.json'),
                            ('check_heavy_leaves.mjs','independent-leaves.json')]:
        with (OUT / output).open('wb') as stream:
            subprocess.run(['node',HERE / program],stdout=stream,check=True)
    it = rt.module('regional_runtime',rt.ROOT / 'evidence' / rt.WORKER / 'release/final/integrated.py')
    native = rt.module('original_compiler',rt.ROOT / 'evidence' / rt.WORKER / 'notes/vega-deletions/frontier/check_frontier.py')
    native.OUT = OUT
    assert native.sha(Path(it.__file__)) == '125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    assert it.FORMAL_REV == req['formal'] and it.MATHLIB == rt.MATHLIB == req['mathlib']
    env = native.restore_runtime(it)
    assert native.sha(rt.FORMAL / 'H1Bridge.lean') == req['registered_source_sha256']
    assert native.sha(rt.FORMAL / 'H1Bridge.olean') == req['registered_object_sha256']
    donors = original_inputs(it,native,req)
    sources, dep, claims = {}, {}, {}
    for name, entry in req['modules'].items():
        path = rt.SOURCE / entry['source']
        data = path.read_bytes()
        assert path.name == name + '.lean' and digest(data) == entry['sha256'] and len(data) == entry['bytes'],name
        src = data.decode()
        assert imports(src) == entry['imports'] and targets(src) == entry['targets'],name
        assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src),name
        sources[name],dep[name],claims[name] = path,set(entry['imports']),entry['targets']
    for filename, expected in original['source_hashes'].items():
        path = generated / filename
        name = path.stem
        assert name not in sources and digest(path.read_bytes()) == expected
        src = path.read_text()
        assert imports(src) == original['imports'][name] and not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src)
        sources[name],dep[name],claims[name] = path,set(imports(src)),targets(src)
    assert len(sources) == 74
    needed = set().union(*dep.values())
    allowed = set(sources) | set(donors) | {'H1Bridge','Init'}
    assert all(imp in allowed or imp.startswith(('Mathlib.','Std.','Init.')) for imp in needed)
    inherited = {imp for name in donors for imp in imports((rt.FORMAL / (name + '.lean')).read_text())}
    supplements = rt.complete_mathlib(env,needed | inherited)
    for name, path in sources.items():
        shutil.copyfile(path,rt.FORMAL / path.name)
    pending = set(sources)
    accepted, errors = {}, {}

    def check(name):
        try:
            print('Checking',name,flush=True)
            rec = native.compile_module(env,name,claims[name])
            shutil.copyfile(rt.FORMAL / (name + '.olean'),OUT / (name + '.olean'))
            return name,rec,None
        except (OSError,RuntimeError,ValueError,subprocess.SubprocessError) as exc:
            return name,None,str(exc)

    while pending:
        level = sorted(n for n in pending if not dep[n] & pending)
        assert level, 'cyclic source imports'
        runnable = []
        for n in level:
            blocked = sorted(dep[n] & set(errors))
            if blocked:
                errors[n] = {'failed_prerequisites':blocked}
            else:
                runnable.append(n)
        with ThreadPoolExecutor(max_workers=2) as executor:
            for name, rec, diagnostic in executor.map(check,runnable):
                if diagnostic:
                    errors[name] = {'diagnostic':diagnostic}
                    print(name,'FAILED',diagnostic,flush=True)
                else:
                    accepted[name] = rec
                    print(name,'ACCEPTED',rec['olean_sha256'],flush=True)
        pending.difference_update(level)
        save(OUT / 'modules.json',{'accepted':accepted,'errors':errors})
    if errors:
        failed = [n for n,b in errors.items() if 'diagnostic' in b]
        raise RuntimeError('Native diagnostics at ' + ', '.join(failed))
    assert set(accepted) == set(sources)
    assert req['theorem'] in accepted['InvariantPhysicalUpper']['axioms']
    assert 'VegaInvariantSubdivision.originalPartition' in accepted['InvariantOriginalPartition']['axioms']
    save(OUT / 'accepted-original-invariant-upper.json',{
        'native_exit':0,'workflow_commit':os.environ['GITHUB_SHA'],'theorem':req['theorem'],
        'root':accepted['InvariantPhysicalUpper'],'typed_partition':accepted['InvariantOriginalPartition'],
        'native_modules':len(accepted),'restored_original_modules':len(donors),'finite_partition':finite,
        'formal':it.FORMAL_REV,'mathlib':it.MATHLIB,'original_bridge':req['registered_object_sha256'],
        'supplements':supplements,'lower_attainment_on_the_segment':'separate finite proof'})


if __name__ == '__main__':
    main()
