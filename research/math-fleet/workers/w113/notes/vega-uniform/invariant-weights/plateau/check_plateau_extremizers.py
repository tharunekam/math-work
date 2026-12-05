"""Restore the full native upper once, then check the exact original extremizer locus."""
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
INV = HERE.parent
sys.path.insert(0,str(INV.parent))
import check_registered_ray as rt

OUT = rt.ROOT / 'invariant-extremizer-verdict'
TRUST = {'propext','Quot.sound','Classical.choice'}
UPPER = 'VegaInvariantSubdivision.Leaf.original_invariant_upper_and_range'
TARGET = 'VegaInvariantPlateau.original_extremizers'


def read(p):
    return json.loads(p.read_bytes())


def sha(b):
    return hashlib.sha256(b).hexdigest()


def save(p, obj):
    p.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')


def imports(s):
    return re.findall(r'^import\s+(\S+)\s*$',s,re.M)


def targets(s):
    return re.findall(r'^#print axioms ([\w.]+)\s*$',s,re.M)


def original_zip(it,native,spec,tag):
    meta = it.api('/actions/artifacts/'+str(spec['id']))
    assert meta['name'] == spec['name'] and meta['workflow_run']['id'] == spec['run']
    assert meta['workflow_run']['head_sha'] == spec['head'] and not meta['expired']
    assert meta['digest'] == 'sha256:'+spec['sha256'] and meta['size_in_bytes'] == spec['bytes']
    file = rt.ROOT / (tag+'.zip')
    it.get_zip(meta,file)
    assert native.sha(file) == spec['sha256']
    return file


def restore(z,records,expected):
    for name,digest in expected.items():
        rec = records[name]
        source = z.read(name+'.lean')
        obj = z.read(name+'.olean')
        stdout = z.read(name+'.log')
        assert rec['exit'] == 0 and sha(source) == digest == rec['source_sha256'],name
        assert rec == json.loads(z.read(name+'.json')),name
        assert sha(obj) == rec['olean_sha256'] and sha(stdout) == rec['stdout_sha256'],name
        assert all(set(v) <= TRUST for v in rec['axioms'].values()),name
        for ext,data in [('lean',source),('olean',obj)]:
            p = rt.FORMAL / (name+'.'+ext)
            if p.exists():
                assert p.read_bytes() == data,name
            else:
                p.write_bytes(data)
    return {name:records[name] for name in expected}


def main():
    OUT.mkdir()
    req = read(HERE/'extremizers-native-request.json')
    assert req['result'] == TARGET
    upper = rt.module('invariant_original_upper_driver',INV/'check_invariant_upper.py')
    integration = rt.module('regional_runtime',rt.ROOT/'evidence'/rt.WORKER/'release/final/integrated.py')
    native = rt.module('native_compiler',rt.ROOT/'evidence'/rt.WORKER/'notes/vega-deletions/frontier/check_frontier.py')
    assert native.sha(Path(integration.__file__)) == '125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    native.OUT = upper.OUT = OUT
    env = native.restore_runtime(integration)
    assert native.sha(rt.FORMAL/'H1Bridge.olean') == req['original_bridge']
    assert integration.FORMAL_REV == req['formal'] and integration.MATHLIB == rt.MATHLIB == req['mathlib']

    meta = req['upper']
    run = integration.api('/actions/runs/'+str(meta['run']))
    assert run['head_sha'] == meta['head'] and run['conclusion'] == 'success'
    with zipfile.ZipFile(original_zip(integration,native,meta,'returned-invariant-upper')) as z:
        assert len(z.namelist()) == len(set(z.namelist()))
        upper_request = json.loads(z.read('physical-native-request.json'))
        assert sha(z.read('physical-native-request.json')) == meta['request_sha256']
        verdict = json.loads(z.read('accepted-original-invariant-upper.json'))
        rep = json.loads(z.read('modules.json'))
        assert not rep['errors'] and verdict['workflow_commit'] == meta['head']
        assert verdict['theorem'] == upper_request['theorem'] == UPPER and verdict['native_exit'] == 0
        assert verdict['root'] == rep['accepted']['InvariantPhysicalUpper'] and UPPER in verdict['root']['axioms']
        assert verdict['original_bridge'] == req['original_bridge'] and verdict['native_modules'] == len(rep['accepted'])
        integer = INV/'native-partition-registry.json'
        assert native.sha(integer) == upper_request['partition_registry_sha256']
        expected = {n:entry['sha256'] for n,entry in upper_request['modules'].items()}
        expected.update({Path(p).stem:digest for p,digest in read(integer)['source_hashes'].items()})
        assert set(expected) == set(rep['accepted'])
        donors = upper.original_inputs(integration,native,upper_request)
        donors.update(restore(z,rep['accepted'],expected))
    ray = req['original_ray']
    with zipfile.ZipFile(original_zip(integration,native,ray,'returned-original-481-objects')) as z:
        pack = json.loads(z.read('modules.json'))['accepted']
        expected = {}
        for entry in ray['modules']:
            name = entry['module']
            path = rt.SOURCE / entry['source']
            assert native.sha(path) == entry['sha256']
            if name not in donors:
                expected[name] = entry['sha256']
            else:
                assert donors[name]['source_sha256'] == pack[name]['source_sha256'] == entry['sha256']
        donors.update(restore(z,pack,expected))
    save(OUT/'restored-original-modules.json',donors)
    sources, dependencies, claims = {},{},{}
    gen = rt.ROOT/'extremizer-shards'
    replay = subprocess.check_output(['node',HERE/'emit_plateau_checks.mjs',gen])
    (OUT/'finite-generation.json').write_bytes(replay)
    with (OUT/'finite-original-census.json').open('wb') as out:
        subprocess.run(['node',HERE/'check_rational_plateau.mjs'],check=True,stdout=out)
    indexed = HERE/'integer-shards.json'
    assert native.sha(indexed) == req['integer_registry_sha256']
    for file,digest in read(indexed)['generated'].items():
        path = gen/file
        assert native.sha(path) == digest
        sources[path.stem] = path
    assert len(sources) == 118
    for name,entry in req['modules'].items():
        file = rt.SOURCE / entry['source']
        assert native.sha(file) == entry['sha256'] and file.stat().st_size == entry['bytes']
        assert file.stem == name and name not in sources
        sources[name] = file
    for name,path in sources.items():
        t = path.read_text()
        assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',t),name
        dependencies[name],claims[name] = set(imports(t)),targets(t)
        if name in req['modules']:
            info = req['modules'][name]
            assert imports(t) == info['imports'] and claims[name] == info['targets']
        shutil.copyfile(path,rt.FORMAL/path.name)
    assert len(sources) == 124
    inherited = {d for n in donors for d in imports((rt.FORMAL/(n+'.lean')).read_text())}
    root = set().union(*dependencies.values())
    assert all(d in donors or d in sources or d in {'H1Bridge','Init'} or d.startswith(('Mathlib.','Init.','Std.')) for d in root)
    extra = rt.complete_mathlib(env,root|inherited)
    pending = set(sources)
    passed,errors = {},{}
    def check(name):
        try:
            entry = native.compile_module(env,name,claims[name])
            shutil.copyfile(rt.FORMAL/(name+'.olean'),OUT/(name+'.olean'))
            return name,entry,None
        except (OSError,RuntimeError,ValueError,subprocess.SubprocessError) as exc:
            return name,None,str(exc)
    while pending:
        level = sorted(n for n in pending if not dependencies[n] & pending)
        assert level
        ready=[]
        for n in level:
            blocked=sorted(dependencies[n]&set(errors))
            if blocked:
                errors[n]={'failed_prerequisites':blocked}
            else:
                ready.append(n)
        with ThreadPoolExecutor(max_workers=2) as pool:
            for n,rec,error in pool.map(check,ready):
                if error:
                    errors[n]={'diagnostic':error}
                    print(n,'FAILED',error,flush=True)
                else:
                    passed[n]=rec
                    print(n,'ACCEPTED',rec['olean_sha256'],flush=True)
        pending.difference_update(level)
        save(OUT/'modules.json',{'accepted':passed,'errors':errors})
    if errors:
        raise RuntimeError('Native diagnostics: '+', '.join(n for n,x in errors.items() if 'diagnostic' in x))
    assert 'VegaPlateauInteger.Checks.original_checked' in passed['InvariantPlateauOriginalChecks']['axioms']
    assert TARGET in passed['InvariantPlateauComplete']['axioms']
    save(OUT/'accepted-original-extremizers.json',{'native_exit':0,'theorem':TARGET,'native_modules':len(passed),
        'original_upper':meta,'original_ray':ray['run'],'restored':len(donors),'mathlib':rt.MATHLIB,
        'formal':integration.FORMAL_REV,'supplements':extra,'root':passed['InvariantPlateauComplete']})


if __name__ == '__main__':
    main()
