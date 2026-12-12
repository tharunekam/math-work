#!/usr/bin/env python3
"""Root's independent byte, command, real-fork and diagnostic receipt review.

Reads evidence only. Does not execute archived Lean or shell text.
"""
import datetime
import hashlib
import json
import re
import stat
import subprocess
import sys
import zipfile
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
TARGET = 'Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1'
PROOF = f'proofs/{TARGET}.lean'
COMMIT = 'fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab'
TREE = '93b024d561903560899db51c1c3c3cc7d8654b81'
BASE = 'c222c2e6059b7489cb6a4632beb43a73ba3f210b'
WORKER = '889438831b4982657b2bcda264ed5cda8302020f'
SOURCE_SHA = '3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409'
SOURCE_BLOB = '39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5'
ZIP_SHA = '5190e92bd7e68e5fab5ef47535c90fd521488ff003e38b753bb7b5c3fafe37ff'
PINS = {
    'tools/check.sh': '84414348e06261a37e47ac0973cc387e8e8ec182',
    'tools/lint.py': '1de1860775096b64aa201a05483e73a5b8309d61',
    'tools/proof_checkout.py': 'a76434322d636a059bee6892d474ebcd23d03242',
    'tools/oma_guard.lean': 'b706f59bb5a3532a0bbff16dc0ca4003d4095aa2',
    'tools/oma_stage.lean': 'e0e6064c6c70e6e184a9186571a4a4131bfc128b',
    'data/catalog.json': '9c9b1d20803851094031450fef9edfa7c1ff393a',
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def read(name):
    return json.loads((HERE / name).read_text())

raw_zip = (HERE / 'artifact.zip').read_bytes()
meta = read('artifact-metadata.json')
assert len(raw_zip) == meta['size_in_bytes'] == 180121
assert sha(raw_zip) == ZIP_SHA == meta['digest'].removeprefix('sha256:')
assert meta['id'] == 16592180956
assert meta['workflow_run']['id'] == 48915412494
assert meta['workflow_run']['head_sha'] == WORKER
with zipfile.ZipFile(HERE / 'artifact.zip') as z:
    infos = z.infolist()
    names = [i.filename for i in infos]
    assert len(names) == len(set(names)) == 25
    assert all(not i.is_dir() and not PurePosixPath(i.filename).is_absolute()
               and '..' not in PurePosixPath(i.filename).parts
               and not stat.S_ISLNK(i.external_attr >> 16) for i in infos)
    data = {i.filename: z.read(i.filename) for i in infos}
index = json.loads(data['SHA256SUMS.json'])
assert len(index) == 24
assert {r['path'] for r in index} == set(data) - {'SHA256SUMS.json'}
for r in index:
    assert len(data[r['path']]) == r['bytes']
    assert sha(data[r['path']]) == r['sha256']
for name, content in data.items():
    assert content == (HERE / 'archive' / name).read_bytes()

source = data['submission.lean']
assert len(source) == 523692 and sha(source) == SOURCE_SHA and blob(source) == SOURCE_BLOB
assert source == (ROOT / 'math-work/lemmas/E64ParentN2xr/engineering/ParentCandidateV7.lean').read_bytes()
assert source == (HERE.parent / 'stock-run-48911708273/archive/submission.lean').read_bytes()
assert not re.search(rb'\b(sorry|admit|axiom)\b', source)
assert source.rstrip().endswith(b'OMA.aA.main Js Jt')

receipt = json.loads(data['receipt.json'])
verdict = json.loads(data['verdict.json'])
manifest = json.loads(data['candidate-manifest.json'])
assert receipt['verdict'] == verdict
assert receipt['exit_code'] == 0 and verdict['verdict'] == 'accepted' and verdict['errors'] == []
assert verdict['file'] == PROOF and verdict['target'] == manifest['expected_target']
assert verdict['target'] == 'OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1'
assert receipt['tested_commit'] == manifest['submission_commit'] == COMMIT
assert receipt['tested_tree'] == manifest['expected_clean_tree'] == TREE
assert receipt['base_commit'] == manifest['upstream_base'] == BASE
assert receipt['worker_head'] == WORKER
assert receipt['verification_mode'] == 'submission_replay'
assert data['tested-commit'].decode().strip() == COMMIT
assert data['tested-tree'].decode().strip() == TREE
assert data['proof-blob'].decode().strip() == SOURCE_BLOB
assert sha(data['candidate-manifest.json']) == '20e4b778a42ca1766b9c2d6e9bdb982e3b37d1e09a14de45c16f468b7f356c24'
assert manifest['expected_import_git_blob'] == 'f718ee013540f81edbcdcfc0f0967711bcc8c1ac'
before = json.loads(data['before-submission-binding.json'])
after = json.loads(data['after-submission-binding.json'])
assert before == after == receipt['submission_binding']
assert before['tested_commit'] == COMMIT and before['tested_tree'] == TREE
assert before['parents'] == [BASE] and before['diff'] == 'A\t' + PROOF
assert before['proof_bytes'] == len(source) and before['proof_sha256'] == sha(source)
assert before['proof_blob'] == blob(source)
assert before['canonical_objects'] == {
    'tools': 'a5c506804bdf1b324f0661b44ec58f93eab1952b',
    'data/catalog.json': PINS['data/catalog.json'],
}
trusted = json.loads(data['before-trusted-inputs.json'])
assert trusted == json.loads(data['after-trusted-inputs.json']) == receipt['trusted_inputs']
assert {k: v['git_blob'] for k, v in trusted.items()} == PINS
assert receipt['formal_commit'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert receipt['mathlib_commit'] == '0df444a360eaa60ab8c11dca51a86af692955474'
assert receipt['lean_version'] == data['lean-version.stdout'].decode()
assert '4.33.1' in receipt['lean_version'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in receipt['lean_version']
commands = json.loads(data['commands.json'])
assert commands == receipt['commands']
assert [c['name'] for c in commands] == ['lean-version', 'formal-pin', 'lint', 'stock-check']
for c in commands:
    assert c['exit_code'] == 0
    assert c['stdout_sha256'] == sha(data[c['name'] + '.stdout'])
    assert c['stderr_sha256'] == sha(data[c['name'] + '.stderr'])
stock = commands[-1]
assert stock['command'] == ['bash', '-x', 'tools/check.sh', PROOF,
                            '/home/runner/work/math-work/math-work/results/verdict.json']
assert stock['seconds'] == 1248.18511907
assert data['stock-check.stdout'] == b''

# Decode only JSON in the timestamped job log, without running trace content.
job_log = (HERE / 'job.log').read_text()
unprefixed = re.sub(r'^\d{4}-\d\d-\d\dT[0-9:.]+Z ', '', job_log, flags=re.M)
decoder = json.JSONDecoder()
matches = []
for m in re.finditer(r'\{', unprefixed):
    try:
        obj, _ = decoder.raw_decode(unprefixed, m.start())
    except json.JSONDecodeError:
        continue
    if obj == receipt:
        matches.append(m.start())
assert len(matches) == 1

# The existing audited parser is lexical only; recompute its results here.
parser = ROOT / 'e64-common-review/parse_stock_diagnostics.py'
assert sha(parser.read_bytes()) == 'c401f36665d36ec4d230b0b3db4f9bb42f12e884483df4711c561afa49776ddb'
parsed = json.loads(subprocess.check_output([
    sys.executable, str(parser), str(HERE / 'archive'),
    '--expected-source-sha256', SOURCE_SHA,
]))
assert parsed['summary']['severity_counts'] == {'information': 3}
assert parsed['summary']['capture_count'] == 1
assert parsed['summary']['unparsed_record_count'] == 0
audit = parsed['audit_observations']
assert sorted(audit['reported_axioms']) == ['Classical.choice', 'Quot.sound', 'propext']
assert audit['reported_axioms_outside_stock_allowlist'] == []
trace = parsed['trace_metadata']
positions = {'guard': len(source.splitlines()) + 127 + 2,
             'nonce': len(source.splitlines()) + 127 + 3,
             'axioms': len(source.splitlines()) + 127 + 4}
assert positions == {'guard': 11087, 'nonce': 11088, 'axioms': 11089}
assert trace['audit_line'] == positions['axioms']
assert trace['guard_insertion_after_line'] == 2 and trace['guard_inserted_lines'] == 127
assert trace['lean_exit_code'] == trace['checker_exit_code'] == 0
assert trace['stock_axiom_scan_result'] == 'OK'
assert all(len(audit[k]) == 1 for k in ['position_bound_guard_indices', 'position_bound_nonce_indices'])

result = {
    'session_id': 'sess-20261211-2304-n2xr',
    'reviewer': 'root',
    'completed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'PASS_INDEPENDENT_ROOT_BYTE_AND_ACTUAL_FORK_REVIEW',
    'run_id': 48915412494, 'job_id': 150441057795, 'artifact_id': meta['id'],
    'official_verdict': verdict['verdict'], 'official_exit_code': receipt['exit_code'],
    'worker': WORKER, 'tested_commit': COMMIT, 'tested_tree': TREE, 'sole_parent': BASE,
    'zip_bytes': len(raw_zip), 'zip_sha256': sha(raw_zip), 'zip_git_blob': blob(raw_zip),
    'zip_members': len(data), 'indexed_members_verified': len(index),
    'all_extracted_files_equal_original_zip': True,
    'source_bytes': len(source), 'source_sha256': sha(source), 'source_git_blob': blob(source),
    'source_equals_candidate_and_initial_accepted_source': True,
    'zero_sorry_admit_or_custom_axiom_tokens': True,
    'all_command_stream_hashes_and_exit_codes_verified': True,
    'single_unchanged_stock_check': stock,
    'before_after_actual_fork_bindings_equal': before,
    'before_after_checker_inputs_equal': trusted,
    'raw_job_log_receipt_equal': True,
    'diagnostic_counts': parsed['summary']['severity_counts'],
    'reconstructed_guard_positions': positions,
    'reported_axioms': audit['reported_axioms'],
    'scope': 'Exact registered bounded common-pattern step accepted on the actual one-proof fork. No upstream PR, merge, full Erdős 64 proof or leaderboard outcome is asserted.',
}
(HERE / 'root-archive-review.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: result[k] for k in ['status', 'tested_commit', 'zip_sha256', 'source_sha256', 'diagnostic_counts', 'reported_axioms']}, indent=2))
