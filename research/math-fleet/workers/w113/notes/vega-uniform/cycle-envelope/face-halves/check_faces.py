"""Kernel-check the certified simplex family against the original weighted Vega graph."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile

FACES = Path(__file__).resolve().parent
FAMILY = FACES.parent
sys.path.insert(0, str(FAMILY.parent))
import check_registered_ray as rt

TARGET = 'VegaFaceHalves.Physical.every_two_pentagon_face'
OUT = rt.ROOT / 'sparse-face-verdict'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def check_tree(entries):
    for path, entry in entries.items():
        file = rt.SOURCE / path
        data = file.read_bytes()
        assert len(data) == entry['bytes'] and sha(data) == entry['sha256'], path
        assert hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == entry['git_blob'], path


def original_objects(registry):
    schedule_dir = FAMILY / 'tubes/native'
    original = read_json(schedule_dir / 'native-schedules.json')
    schedule = read_json(rt.SOURCE / 'uniform/cycle-tubes/native-census/TubeScheduleCensus.json')
    sources = registry['original_sources']
    outputs = {}

    def put(name, raw, src_hash, obj_hash):
        src = rt.SOURCE / sources[name]
        assert sha(raw) == obj_hash and sha(src.read_bytes()) == src_hash, name
        (rt.FORMAL / (name + '.olean')).write_bytes(raw)
        shutil.copyfile(src, rt.FORMAL / src.name)
        outputs[name] = {'source_sha256': src_hash, 'object_sha256': obj_hash, 'bytes': len(raw)}

    for name, compressed, receipt, key in [
        ('C00PrimitiveGuard', 'notes/c00-sharpness/C00PrimitiveGuard.olean.xz',
         'notes/c00-sharpness/C00PrimitiveGuard.json', 'object_sha256'),
        ('CycleFamily','uniform/cycle-family/CycleFamily.olean.xz','uniform/cycle-family/native.json','olean_sha256'),
        ('TubeScheduleCensus','uniform/cycle-tubes/native-census/TubeScheduleCensus.olean.xz',
         'uniform/cycle-tubes/native-census/TubeScheduleCensus.json','olean_sha256')]:
        meta = read_json(rt.SOURCE / receipt)
        put(name, lzma.decompress((rt.SOURCE / compressed).read_bytes()), meta['source_sha256'], meta[key])

    archive = (schedule_dir / 'original-schedule-objects.tar.xz').read_bytes()
    assert len(archive) == original['archive_bytes'] and sha(archive) == original['archive_sha256']
    with tarfile.open(fileobj=io.BytesIO(archive), mode='r:xz') as tar:
        for name, meta in original['objects'].items():
            members = [m for m in tar.getmembers() if m.isfile() and Path(m.name).name == name + '.olean']
            assert len(members) == 1, name
            put(name, tar.extractfile(members[0]).read(), meta['source_sha256'], meta['object_sha256'])
    assert set(outputs) == set(sources)
    assert {name: outputs[name]['object_sha256'] for name in schedule['imports']} == schedule['imports']
    assert schedule['exit'] == 0 and schedule['masks'] == 8192
    write_json(OUT / 'authenticated-original-imports.json', outputs)


def main():
    OUT.mkdir()
    request = read_json(FACES / 'sparse-face-request.json')
    source_index = FACES / 'sparse-face-registry.json'
    assert sha(source_index.read_bytes()) == request['registry_sha256']
    registry = read_json(source_index)
    assert request['result'] == registry['result'] == TARGET
    check_tree(registry['files'])
    shutil.copyfile(source_index, OUT / source_index.name)
    arithmetic = subprocess.check_output(['node', str(FAMILY / 'verify_face_halves.mjs')])
    assert arithmetic == (FAMILY / 'face-half-replay.json').read_bytes()
    (OUT / 'original-integer-check.json').write_bytes(arithmetic)
    generated = rt.ROOT / 'sparse-face-generated'
    subprocess.run(['node', FACES / 'emit_face_proof.mjs', FAMILY / 'face-half-selectors.json', generated], check=True)
    manifest = read_json(FACES / 'face-source-index.json')
    assert (generated / 'face-source-index.json').read_bytes() == (FACES / 'face-source-index.json').read_bytes()
    assert len(manifest) == 111

    it = rt.module('regional_runtime', rt.ROOT / 'evidence' / rt.WORKER / 'release/final/integrated.py')
    native = rt.module('source_checker', rt.ROOT / 'evidence' / rt.WORKER / 'notes/vega-deletions/frontier/check_frontier.py')
    native.OUT = OUT
    assert native.sha(Path(it.__file__)) == '125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc'
    assert it.FORMAL_REV == request['formal'] and it.MATHLIB == rt.MATHLIB == request['mathlib']
    env = native.restore_runtime(it)
    common = read_json(OUT / 'runtime.json')
    assert common['zip'] == request['original_runtime']['artifact_id']
    assert common['sha256'] == request['original_runtime']['zip_sha256']
    assert request['original_runtime']['lean_revision'] in common['runtime']['lean']
    assert native.sha(rt.FORMAL / 'H1Bridge.lean') == request['registered_source_sha256']
    assert native.sha(rt.FORMAL / 'H1Bridge.olean') == request['registered_object_sha256']
    original_objects(registry)

    sources = {name: rt.SOURCE / path for name, path in registry['native_sources'].items()}
    for name, fields in manifest.items():
        src = generated / (name + '.lean')
        assert sha(src.read_bytes()) == fields['sha256'] and src.stat().st_size == fields['bytes'], name
        sources[name] = src
    texts = {name: src.read_text() for name, src in sources.items()}
    imports = {name: re.findall(r'^import\s+(\S+)\s*$', content, re.M) for name, content in texts.items()}
    root_imports = {imp for values in imports.values() for imp in values}
    allowed = set(sources) | set(registry['original_sources']) | {'H1Bridge'}
    for imp in sorted(root_imports):
        assert imp in allowed or imp.startswith(('Mathlib.', 'Init.', 'Std.')), imp
    supplements = rt.complete_mathlib(env, root_imports)
    for name, src in sources.items():
        assert not re.search(r'\b(?:sorry|admit|axiom)\b', texts[name]), name
        shutil.copyfile(src, rt.FORMAL / (name + '.lean'))

    accepted, errors = {}, {}
    pending = set(sources)

    def check(name):
        decls = re.findall(r'^#print axioms ([\w.]+)\s*$', texts[name], re.M)
        try:
            entry = native.compile_module(env, name, decls)
            shutil.copyfile(rt.FORMAL / (name + '.olean'), OUT / (name + '.olean'))
            return name, entry, None
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
            return name, None, str(exc)

    while pending:
        level = sorted(name for name in pending if not pending.intersection(imports[name]))
        assert level, 'cyclic imports'
        runnable = []
        for name in level:
            blocker = sorted(set(imports[name]).intersection(errors))
            if blocker:
                errors[name] = {'failed_prerequisites': blocker}
            else:
                runnable.append(name)
        with ThreadPoolExecutor(max_workers=2) as pool:
            for name, entry, error in pool.map(check, runnable):
                if error is None:
                    accepted[name] = entry
                else:
                    errors[name] = {'diagnostic': error}
                print(name, 'ACCEPTED' if error is None else 'FAILED', flush=True)
        pending.difference_update(level)
        write_json(OUT / 'modules.json', {'accepted': accepted, 'errors': errors})
    if errors:
        raise RuntimeError('native diagnostics for ' + ', '.join(errors))
    assert TARGET in accepted['FaceHalfComplete']['axioms']
    write_json(OUT / 'accepted-every-original-two-pentagon-face.json', {
        'native_exit': 0, 'workflow_commit': os.environ['GITHUB_SHA'], 'theorem': TARGET,
        'original_bridge_object': native.BRIDGE, 'formal': it.FORMAL_REV, 'mathlib': rt.MATHLIB,
        'supplements': supplements, 'modules': len(accepted), 'source_registry_sha256': request['registry_sha256'],
        'unordered_faces': 2145, 'typed_diagonals': 66, 'subtriangles_on_distinct_faces': 2147,
        'independent_exact_computation': json.loads(arithmetic),
        'native_root': accepted['FaceHalfComplete']})


if __name__ == '__main__':
    main()
