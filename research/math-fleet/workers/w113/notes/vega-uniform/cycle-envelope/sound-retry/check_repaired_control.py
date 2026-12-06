"""Recover the prior 17 proved modules and compile only the real coefficient interpretation."""
from pathlib import Path
from zipfile import ZipFile
import hashlib
import importlib.util
import io
import json
import os
import re
import shutil
import tarfile

ROOT = Path(os.environ['GITHUB_WORKSPACE'])
WORKER = Path('research/math-fleet/workers/w113')
NEW = ROOT / 'control' / WORKER
OLD = ROOT / 'original' / WORKER
FAMILY = Path('notes/vega-uniform/cycle-envelope')
REC = NEW / 'checks/original-uniform-cycle-readback'
OUT = ROOT / 'cycle-control-verdict'
TARGET = 'CycleControlSound'
THEOREM = 'VegaCycleControls.nonnegative_for_every_record'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def module(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def read_json(path):
    return json.loads(path.read_bytes())

def check_objects(request, build):
    digest = '416b8fc769d6c94d15d392a9e8fa09866f27f9f75d00c954923a4d788cc177ec'
    packet = REC / '15950227580-original.zip'
    if not packet.is_file():
        packet=Path(os.environ['RUNNER_TEMP'])/'w113-sealed-recovery/uniform-cycle/15950227580-original.zip'
    assert len(packet.read_bytes()) == 995028 and sha(packet.read_bytes()) == digest
    accepted = {}
    old_entries = {m['module']:m for m in request['modules']}
    with ZipFile(packet) as archive:
        assert archive.testzip() is None and len(set(archive.namelist())) == len(archive.namelist())
        modules = json.loads(archive.read('modules.json'))
        assert set(modules['errors']) == {TARGET} and len(modules['accepted']) == 17
        for name, row in modules['accepted'].items():
            assert row == json.loads(archive.read(name + '.json')) and row['exit'] == 0
            assert row['source_sha256'] == sha(archive.read(name + '.lean')) == old_entries[name]['sha256']
            assert row['stdout_sha256'] == sha(archive.read(name + '.log'))
            assert row['command'] == ['lean','-j1','-DautoImplicit=false','-o',name+'.olean',name+'.lean']
            assert set(row['axioms']) == set(old_entries[name]['theorems'])
            assert all(set(v) <= {'propext','Classical.choice','Quot.sound'} for v in row['axioms'].values())
            if name + '.olean' in archive.namelist():
                assert sha(archive.read(name + '.olean')) == row['olean_sha256']
            accepted[name] = row
        assert 'VegaCycleBalls.all_original_balls' in accepted['CycleRayBalls']['axioms']
        assert accepted['CycleFiniteControls']['axioms'] == {'VegaCycleControls.all_controls':[], 'VegaCycleControls.row_count':[]}
        (build/'RayBernstein.olean').write_bytes(archive.read('RayBernstein.olean'))
        (OUT/'previous-failure.log').write_bytes(archive.read(TARGET+'.log'))
        (OUT/'RayBernstein.json').write_bytes(archive.read('RayBernstein.json'))
    native_dir = OLD / FAMILY / 'native/complete-controls'
    side = read_json(native_dir / 'verified-control-objects.json')
    assert (side['rows'],side['inequalities']) == (6197,18591)
    assert side['coefficient_table_sha256'] == sha((OLD/FAMILY/'all-controls.txt').read_bytes())
    pieces = []
    for part in side['parts']:
        raw = (native_dir/part['name']).read_bytes()
        assert len(raw) == part['bytes'] and sha(raw) == part['sha256']
        pieces.append(raw)
    tar = b''.join(pieces)
    assert sha(tar) == side['bundle_sha256'] == '495b6087a006bbbbb87518a1fdfdaddf66099cb27e9260864f57e826603927b0'
    assert len(tar) == side['bundle_bytes'] == 4067556
    expected = {'CycleControlRows','CycleFiniteControls'} | {'CycleControls%02d'%i for i in range(10)}
    assert set(side['modules']) == expected
    selected = {}
    with tarfile.open(fileobj=io.BytesIO(tar),mode='r:xz') as tf:
        for member in tf.getmembers():
            name = Path(member.name).stem
            if not member.isfile() or Path(member.name).suffix != '.olean':
                continue
            assert name in expected and name not in selected, member.name
            raw = tf.extractfile(member).read()
            entry = side['modules'][name]
            assert entry['source'] == accepted[name]['source_sha256'] == sha((OLD/old_entries[name]['source']).read_bytes())
            assert entry['axioms'] == accepted[name]['axioms']
            assert sha(raw) == entry['object'] and len(raw) == entry['object_bytes']
            (build/(name+'.olean')).write_bytes(raw)
            selected[name] = {'source_sha256':entry['source'],'basis_object_sha256':sha(raw),
                              'previous_hosted_object_sha256':accepted[name]['olean_sha256']}
    assert set(selected) == expected
    return {'original_zip_sha256': digest,'original_run':47546973883,'original_artifact':15950227580,
            'original_native_modules':accepted,'restored_controls':selected,
            'basis_sha256':side['bundle_sha256'],'rows':6197,'coefficient_identities':18591}

def main():
    OUT.mkdir()
    plan = read_json(NEW/FAMILY/'sound-retry/request.json')
    assert plan['source_path'] == str(FAMILY/(TARGET+'.lean'))
    theorem_source = NEW / plan['source_path']
    assert sha(theorem_source.read_bytes()) == plan['source_sha256']
    old_req = read_json(OLD/'notes/vega-uniform/cycle-ball-request.json')
    old = next(m for m in old_req['modules'] if m['module'] == TARGET)
    assert old['sha256'] == plan['original_source_sha256'] == sha((OLD / old['source']).read_bytes())
    assert old['sha256'] != plan['source_sha256'] and old['theorems'] == [THEOREM]
    substrate = module('registered_runtime', OLD/'notes/vega-uniform/check_registered_ray.py')
    ev = ROOT / 'evidence' / WORKER
    it = substrate.module('regional_runtime',ev/'release/final/integrated.py')
    native = substrate.module('source_checker',ev/'notes/vega-deletions/frontier/check_frontier.py')
    assert native.sha(Path(it.__file__)) == '125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    assert (it.FORMAL_REV,it.MATHLIB) == (old_req['formal'],old_req['mathlib'])
    native.OUT = OUT
    env = native.restore_runtime(it)
    formal = ROOT/'formal'
    rt = read_json(OUT/'runtime.json')
    assert (rt['zip'],rt['sha256'],native.sha(formal/'H1Bridge.olean')) == (old_req['original_runtime']['artifact_id'],old_req['original_runtime']['zip_sha256'],old_req['registered_object_sha256'])
    assert old_req['original_runtime']['lean_revision'] in rt['runtime']['lean']
    replay = check_objects(old_req, formal)
    native.record('prior-reused.json',replay)
    names = re.findall(r'^import\s+(\S+)',theorem_source.read_text(),re.M)
    assert sorted(n for n in names if not n.startswith('Mathlib.')) == ['CycleFiniteControls','RayBernstein']
    substrate.complete_mathlib(env,names)
    shutil.copyfile(theorem_source,formal/theorem_source.name)
    shutil.copyfile(theorem_source,OUT/theorem_source.name)
    result = native.compile_module(env,TARGET,[THEOREM])
    assert result['exit'] == 0 and result['source_sha256'] == plan['source_sha256']
    shutil.copyfile(formal/(TARGET+'.olean'),OUT/(TARGET+'.olean'))
    assert native.sha(OUT/(TARGET+'.olean')) == result['olean_sha256']
    native.record('verified-full-coefficient-family.json',{
        'run':int(os.environ['GITHUB_RUN_ID']),'commit':os.environ['GITHUB_SHA'],
        'compiled':[TARGET],'preserved_original_modules':17,'scope':'every genuine coefficient record at every real parameter in its closed interval',
        'original_physical_balls':66,'coefficient_records':6197,'coefficient_controls':18591,
        'prior_receipt_sha256':native.sha(OUT/'prior-reused.json'),'module':result})
    print('REPAIRED_REAL_COEFFICIENT_THEOREM',THEOREM,result['olean_sha256'],flush=True)

if __name__ == '__main__':
    main()
