"""Check the literal Actions archive and exact source files against their immutable hashes."""
import hashlib
import json
from pathlib import Path
import re
import zipfile

root = Path(__file__).resolve().parent
source = json.loads((root / 'source.json').read_text())
receipt = json.loads((root / 'receipt.json').read_text())
metadata = json.loads((root / 'official-artifact.json').read_text())
archive = root / 'artifact.zip'
expected_zip = '1fea31b59bfaf7ab52b842ff5b824b36c3406ac0c73c94848efe4145d3a2d9f5'
assert hashlib.sha256(archive.read_bytes()).hexdigest() == expected_zip
assert metadata['id'] == 15928113804 and metadata['digest'] == 'sha256:' + expected_zip
assert receipt['archive_sha256'] == expected_zip and receipt['job_id'] == 145628118413
for directory, key in [('proofs', 'accepted_proof_git_blob'), ('statements', 'statement_git_blob')]:
    raw = (root / 'upstream' / directory / 'mo-121687.lean').read_bytes()
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() == source[key]
with zipfile.ZipFile(archive) as z:
    assert len(z.namelist()) == 54 and z.testzip() is None
    environment = json.loads(z.read('environment.json'))
    assert environment == receipt['environment']
    assert environment['worker_commit'] == 'f371f86ade3da2a66c4832a7d8ec3aed94af5b5a'
    assert environment['mathlib-revision'] == source['mathlib_commit']
    assert environment['formal-revision'] == source['formal_conjectures_commit']
    assert environment['upstream_commit'] == source['upstream_commit']
    assert set(environment['sources']) == {p.name for p in (root / 'lean').glob('*.lean')}
    for name, expected in environment['sources'].items():
        raw = (root / 'lean' / name).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == expected, name
        assert not re.search(rb'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', raw), name
    verdict = json.loads(z.read('verdict.json'))
    assert len(verdict) == 10 and set(verdict.values()) == {'passed'}
    assert verdict == receipt['verdict']
    for label, row in receipt['all_commands'].items():
        assert json.loads(z.read(label + '.command.json')) == row['command']
        assert int(z.read(label + '.exit')) == row['exit'] == 0
        assert z.read(label + '.stderr').decode() == row['stderr'] == ''
        assert z.read(label + '.stdout').decode() == row['stdout']
    for name in environment['sources']:
        label = Path(name).stem
        row = receipt['all_commands'][label]
        assert {'-DautoImplicit=false', '-DwarningAsError=true'} <= set(row['command'])
        assert 'warning:' not in row['stdout'] and 'error:' not in row['stdout']
    assert z.read('Exact.stdout').decode().strip() == "'MO121687Supplement.strict_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]"
print('Verified 8 supplemental sources, 10 compiled modules and 13 command receipts.')
