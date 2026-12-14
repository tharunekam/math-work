#!/usr/bin/env python3
"""Prepare the owned row707 diagnostic from the frozen row692 pipeline."""
from pathlib import Path
import hashlib, json, shutil

ROOT = Path('/workspace/scratch/8689b715cd6a')
BUILD = ROOT / 'row707-9a73-build'
VERIFY = BUILD / 'packet/verification/erdos1052/session-9a73/row707'
GEN = VERIFY / 'generator'
TEMPLATE = ROOT / 'row692-9a73-build/packet/verification/erdos1052/session-9a73/row692/generator'
CLAIM = 'b3f0cd3a0c192c8fe7a1d902c0a0834dd5373090'
sha = lambda data: hashlib.sha256(data).hexdigest()
gitblob = lambda data: hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
identity = json.loads((BUILD / 'inputs/identity.json').read_text())
original = (BUILD / 'inputs/OriginalCellOrdinary14489.lean').read_bytes()
assert sha(original) == identity['source_sha256']
assert gitblob(original) == identity['source_blob']
assert original.decode().count(identity['certificate']) == 2
assert (identity['row'], identity['mode'], identity['base'], identity['original_index'], identity['cut_exponent']) == (707, 'ordinary', 14489, 431, 57)
GEN.mkdir(parents=True, exist_ok=True)
(VERIFY / 'inputs').mkdir(exist_ok=True)
manifest_bytes = (ROOT / 'row692-9a73-build/inputs/original-manifest.json').read_bytes()
assert sha(manifest_bytes) == 'bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04'
(BUILD / 'inputs/original-manifest.json').write_bytes(manifest_bytes)
(VERIFY / 'inputs/manifest.json').write_bytes(manifest_bytes)
(VERIFY / 'inputs/CellOrdinary14489.lean').write_bytes(original)
for filename in ['identity.json', 'claim-identities.json']:
    shutil.copyfile(BUILD / 'inputs' / filename, VERIFY / 'inputs' / filename)
assert json.loads(manifest_bytes)['rows'][707]['certificate'] == identity['certificate']

trace = (TEMPLATE / 'CompactTrace9a73.lean').read_text()
trace = trace.replace('Row692', 'Row707').replace('let w := 17041', 'let w := 14489').replace('sixHoles', 'ordinary')
trace = trace.replace(r'packet_index\":692', r'packet_index\":707')
trace = trace.replace(r'base\":17041', r'base\":14489')
trace = trace.replace(r'original_index\":54', r'original_index\":431')
assert 'Row692' not in trace and '17041' not in trace and 'sixHoles' not in trace
assert r'packet_index\":707' in trace and r'original_index\":431' in trace
(GEN / 'CompactTrace9a73.lean').write_text(trace)

driver = (TEMPLATE / 'run.py').read_text()
driver = driver.replace('Row692', 'Row707').replace('row692', 'row707').replace('packet692', 'packet707').replace('packet 692', 'packet 707')
driver = driver.replace('45c36fdea1db2a0d8ab7d5620403ad25d654caf4', CLAIM)
driver = driver.replace('CellSixHoles17041', 'CellOrdinary14489')
driver = driver.replace('c34385b887273661e554cf54696fedf7d493da9a732817b1e6cd4f90683a461c', identity['source_sha256'])
driver = driver.replace('7b988f697ec8d7f7592b620182ce24880d2ecbca', identity['source_blob'])
driver = driver.replace('PACKET_INDEX = 692', 'PACKET_INDEX = 707')
driver = driver.replace('"sixHoles", 17041, 54, "CellOrdinary14489"', '"ordinary", 14489, 431, "CellOrdinary14489"')
assert 'Row692' not in driver and '17041' not in driver and 'sixHoles' not in driver
assert 'MEMORY_MIB = 2200' in driver and 'COMMAND_SECONDS = 300' in driver
compile(driver, str(GEN / 'run.py'), 'exec')
(GEN / 'run.py').write_text(driver)

deps = [ROOT / 'e1052-build/PureNumericDefault.lean', ROOT / 'math-work/lemmas/H3ResidualF2f3/Composition.lean', ROOT / 'math-work/lemmas/H3SegmentedF2f3/Adapter.lean', ROOT / 'math-work/lemmas/E1052Session9a73/Frontier.lean']
expected = ['a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c', 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b', '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f', 'da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4']
bindings = []
for path, digest in zip(deps, expected):
    raw = path.read_bytes()
    assert sha(raw) == digest
    obj = path.with_suffix('.olean')
    bindings.append({'path': str(path), 'source_sha256': digest, 'source_git_blob': gitblob(raw), 'object_path': str(obj), 'object_sha256_before_trace': sha(obj.read_bytes())})
(VERIFY / 'inputs/dependency-bindings-before.json').write_text(json.dumps(bindings, indent=2) + '\n')
shutil.copyfile(Path(__file__), GEN / 'prepare_generator.py')
print(json.dumps({'generator': str(GEN), 'trace_sha256': sha(trace.encode()), 'driver_sha256': sha(driver.encode()), 'identity_sha256': sha((VERIFY / 'inputs/identity.json').read_bytes()), 'proof_status': 'untrusted_diagnostic_only'}, sort_keys=True))
