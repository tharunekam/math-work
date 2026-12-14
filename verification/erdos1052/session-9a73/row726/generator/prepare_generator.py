#!/usr/bin/env python3
"""Prepare row726's owned untrusted diagnostic from frozen accepted row707."""
from pathlib import Path
import hashlib, json, shutil

ROOT = Path('/workspace/scratch/8689b715cd6a')
BUILD = ROOT / 'row726-9a73-build'
VERIFY = BUILD / 'packet/verification/erdos1052/session-9a73/row726'
GEN = VERIFY / 'generator'
TEMPLATE = ROOT / 'row707-9a73-build/packet/verification/erdos1052/session-9a73/row707/generator'
sha = lambda data: hashlib.sha256(data).hexdigest()
blob = lambda data: hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
identity = json.loads((BUILD / 'inputs/identity.json').read_text())
original = (BUILD / 'inputs/OriginalCellOrdinary16693.lean').read_bytes()
assert sha(original) == identity['source_sha256']
assert blob(original) == identity['source_blob']
assert original.decode().count(identity['certificate']) == 2
assert (identity['row'], identity['mode'], identity['base'], identity['original_index'], identity['cut_exponent'], identity['encoded_actions']) == (726, 'ordinary', 16693, 518, 45, 858)
assert identity['claim_commit'] == '1c7d5320e58b28e03e4db80deb68a2ffb5b50080'
GEN.mkdir(parents=True, exist_ok=True)
(VERIFY / 'inputs').mkdir(exist_ok=True)
manifest = (ROOT / 'row692-9a73-build/inputs/original-manifest.json').read_bytes()
assert sha(manifest) == 'bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04'
assert blob(manifest) == '495b38b277d8e9a0689fa1be8b8db3977455877b'
assert json.loads(manifest)['rows'][726]['certificate'] == identity['certificate']
(BUILD / 'inputs/original-manifest.json').write_bytes(manifest)
(VERIFY / 'inputs/manifest.json').write_bytes(manifest)
(VERIFY / 'inputs/CellOrdinary16693.lean').write_bytes(original)
for filename in ['identity.json', 'claim-identity.json']:
    shutil.copyfile(BUILD / 'inputs' / filename, VERIFY / 'inputs' / filename)

trace_raw = (TEMPLATE / 'CompactTrace9a73.lean').read_bytes()
driver_raw = (TEMPLATE / 'run.py').read_bytes()
emitter_raw = (TEMPLATE / 'generate_proofs.py').read_bytes()
assert sha(trace_raw) == '4d6473cf86c3c4dc5b624f2c33759f26ca0a5271df54f8a80c38bca4821d13be'
assert sha(driver_raw) == '42c549ac5412ffa4e62a58be4af45a712934c9116081163a376f0c4b4253e448'
assert sha(emitter_raw) == 'a731791a96e75e423338f21e8109b93297a24c34f9a1696d739d726e97415b13'
trace = trace_raw.decode().replace('Row707', 'Row726').replace('let w := 14489', 'let w := 16693')
trace = trace.replace(r'packet_index\":707', r'packet_index\":726')
trace = trace.replace(r'base\":14489', r'base\":16693')
trace = trace.replace(r'original_index\":431', r'original_index\":518')
assert 'Row707' not in trace and '14489' not in trace
assert r'packet_index\":726' in trace and r'original_index\":518' in trace
(GEN / 'CompactTrace9a73.lean').write_text(trace)

driver = driver_raw.decode()
for old, new in [
    ('Row707', 'Row726'), ('row707', 'row726'), ('packet707', 'packet726'), ('packet 707', 'packet 726'),
    ('b3f0cd3a0c192c8fe7a1d902c0a0834dd5373090', identity['claim_commit']),
    ('CellOrdinary14489', 'CellOrdinary16693'),
    ('009b04dfdb8cb0d156cc17874c99e6bdfb6f4bbf579f3e09adb5bac723326eb9', identity['source_sha256']),
    ('aeb522badf430856a0993408f8f31cedc01238c7', identity['source_blob']),
    ('PACKET_INDEX = 707', 'PACKET_INDEX = 726'),
    ('"ordinary", 14489, 431, "CellOrdinary16693"', '"ordinary", 16693, 518, "CellOrdinary16693"'),
]:
    assert old in driver, old
    driver = driver.replace(old, new)
assert 'Row707' not in driver and '14489' not in driver and 'PACKET_INDEX = 726' in driver
assert 'MEMORY_MIB = 2200' in driver and 'COMMAND_SECONDS = 300' in driver
compile(driver, str(GEN / 'run.py'), 'exec')
(GEN / 'run.py').write_text(driver)
(GEN / 'generate_proofs.py').write_bytes(emitter_raw)

deps = [ROOT / 'e1052-build/PureNumericDefault.lean', ROOT / 'math-work/lemmas/H3ResidualF2f3/Composition.lean', ROOT / 'math-work/lemmas/H3SegmentedF2f3/Adapter.lean', ROOT / 'math-work/lemmas/E1052Session9a73/Frontier.lean']
expected = ['a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c', 'ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b', '3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f', 'da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4']
bindings = []
for path, digest in zip(deps, expected):
    raw = path.read_bytes()
    assert sha(raw) == digest
    obj = path.with_suffix('.olean')
    bindings.append({'path': str(path), 'source_sha256': digest, 'source_git_blob': blob(raw), 'object_path': str(obj), 'object_sha256_before_trace': sha(obj.read_bytes())})
(VERIFY / 'inputs/dependency-bindings-before.json').write_text(json.dumps(bindings, indent=2) + '\n')
shutil.copyfile(Path(__file__), GEN / 'prepare_generator.py')
print(json.dumps({'generator': str(GEN), 'trace_sha256': sha(trace.encode()), 'driver_sha256': sha(driver.encode()), 'emitter_sha256': sha(emitter_raw), 'proof_status': 'untrusted_diagnostic_only'}, sort_keys=True))
