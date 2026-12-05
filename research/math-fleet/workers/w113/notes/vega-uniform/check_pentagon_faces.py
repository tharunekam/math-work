"""Replay the complete original mask census and check the physical independence theorem."""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess

import check_registered_ray as runtime

DIRECTORY = 'face-independence-verdict'
THEOREM = 'VegaFaceMasks.Physical.greatest_original_independent_mass'
TARGET = 'face-independence'
runtime.TARGETS[TARGET] = (
    'face-independence-request.json', DIRECTORY, 'face-independence-source-bindings.json',
    'accepted-physical-pentagon-faces.json', THEOREM,
    'greatest independent-set mass of the original weighted graph throughout every closed two-pentagon face')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    record = json.loads((runtime.HERE / 'face-independence-request.json').read_bytes())
    registry = runtime.HERE / 'face-independence-source-bindings.json'
    assert sha(registry) == record['source_registry_sha256']
    bound = json.loads(registry.read_bytes())
    assert bound['modules'] == record['modules'] and bound['data'] == record['data']
    for entry in bound['modules'] + bound['data']:
        path = runtime.SOURCE / entry['source']
        assert sha(path) == entry['sha256'] and path.stat().st_size == entry['bytes']
        blob = hashlib.sha1(b'blob ' + str(path.stat().st_size).encode() + b'\0' + path.read_bytes()).hexdigest()
        assert blob == entry['git_blob'], path
    package = runtime.HERE / 'cycle-envelope'
    arithmetic = subprocess.check_output(['node', str(package / 'pair_independence.mjs')])
    assert arithmetic == (package / 'pair-independence.json').read_bytes()
    matrix = json.loads(arithmetic)['two_pentagon_faces']
    assert matrix['unordered_distinct_pairs'] == 2145
    assert matrix['common_maximizer'] == 2141 and matrix['independent_set_pair_comparisons'] == 379665
    try:
        runtime.main(TARGET)
    finally:
        out = runtime.ROOT / DIRECTORY
        out.mkdir(exist_ok=True)
        (out / 'original-pair-replay.json').write_bytes(arithmetic)
        shutil.copyfile(registry, out / registry.name)
        for entry in bound['modules']:
            source = runtime.SOURCE / entry['source']
            shutil.copyfile(source, out / source.name)


if __name__ == '__main__':
    main()
