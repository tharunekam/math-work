#!/usr/bin/env python3
"""Read-only authentication of the completed row649 publication; no Lean execution."""
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import tarfile
from datetime import datetime, timezone

REPO = Path('/workspace/scratch/0a03c6b9bb35/math-work-session-7a76')
COMMIT = '9f2c8c3730167066a82700cf8a4b65ac89fe772a'
PREFIX = 'verification/erdos1052/session-7a76/row649/hosted/runs/run-49236609763-attempt-1'
OUTPUT = Path(__file__).resolve().parent
RUNNER = 'd682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044'
RUNTIME = '58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a'
RESULT = 'b7b9c29f72c871f2ef5892220d1ba09f6bee3bb045efdb117ada0f8ebcaa87d2'
ARCHIVE = '71b579c82b79906833eeaa112a08a2e62024acd84fc8ca6676e7131fc119ab65'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO, timeout=180)

def read(path):
    return git('show', COMMIT + ':' + PREFIX + '/' + path)

def index(data):
    entries = {}
    for line in data.decode().splitlines():
        expected, name = line.split('  ', 1)
        assert name not in entries and not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts
        entries[name] = expected
    return entries

tree = {}
for row in git('ls-tree', '-r', '-z', COMMIT, '--', PREFIX).split(b'\0'):
    if row:
        meta, full = row.decode().split('\t', 1)
        mode, kind, object_id = meta.split()
        assert mode == '100644' and kind == 'blob'
        tree[full.removeprefix(PREFIX + '/')] = object_id
checksums = read('SHA256SUMS')
publication_index = index(checksums)
assert set(tree) == set(publication_index) | {'SHA256SUMS'}
assert blob(checksums) == tree['SHA256SUMS']
compressed = read('complete-evidence.tar.gz')
assert len(compressed) == 11091119 and sha(compressed) == ARCHIVE
assert blob(compressed) == tree['complete-evidence.tar.gz']
uncompressed = gzip.decompress(compressed)  # Validate complete CRC/trailer, not merely tar termination.
members = {}
with tarfile.open(fileobj=io.BytesIO(uncompressed), mode='r:') as tar:
    for member in tar.getmembers():
        name = member.name
        assert member.isfile() and name not in members and not PurePosixPath(name).is_absolute()
        assert '..' not in PurePosixPath(name).parts
        content = tar.extractfile(member).read()
        assert len(content) == member.size
        members[name] = content
assert len(members) == 382
published = {'complete-evidence.tar.gz': compressed, 'SHA256SUMS': checksums}
for name, expected in publication_index.items():
    if name in published:
        content = published[name]
    elif name.startswith('raw/'):
        content = members[name.removeprefix('raw/')]
    elif name.startswith('readable-lean/'):
        content = members[name.removeprefix('readable-lean/')]
    elif name in members:
        content = members[name]
    else:
        content = read(name)
    assert sha(content) == expected and blob(content) == tree[name], name
    published[name] = content
archive_meta = json.loads(published['archive.json'])
assert archive_meta['bytes'] == len(compressed) and archive_meta['files'] == len(members) and archive_meta['sha256'] == ARCHIVE
lean_index = json.loads(published['readable-lean-index.json'])
assert len(lean_index) == 93
assert {r['path'] for r in lean_index} == {n for n in published if n.startswith('readable-lean/')}
for row in lean_index:
    data = published[row['path']]
    assert len(data) == row['bytes'] and sha(data) == row['sha256']

cp = 'row649/canonical/'
result = json.loads(members[cp + 'result.json'])
manifest = json.loads(members[cp + 'source-manifest.json'])
commands = json.loads(members[cp + 'commands.json'])
reconstruction = json.loads(members['row649/reconstruction-result.json'])
assert sha(members[cp + 'result.json']) == RESULT
assert result['status'] == reconstruction['status'] == 'passed'
assert result['commands_passed'] == result['commands_total'] == len(commands) == 61
assert result['runner_sha256'] == RUNNER and result['runtime_manifest_sha256'] == RUNTIME
assert sha(members[cp + 'verify.py']) == RUNNER
assert sha(members[cp + 'runtime-manifest.json']) == RUNTIME
assert result['source_manifest_sha256'] == sha(members[cp + 'source-manifest.json']) == reconstruction['canonical_manifest_sha256']
assert manifest['generation_control_commit'] == '3d0821b74d88388bc774a49d5e9c8327390ce3a3'
assert manifest['source_commit'] is None
assert result['stock_checker_verdict'] is None and result['upstream_publication'] is None
assert result['memory_mib'] == 3500 and result['compile_seconds'] == result['kernel_seconds'] == 300
assert result['runtime_before']['status'] == result['runtime_after']['status'] == 'passed'
assert result['runtime_before']['binary_sha256'] == result['runtime_after']['binary_sha256']
assert len(manifest['sources']) == 29 and len(manifest['axiom_targets']) == 45
assert [r['declaration'] for r in result['axiom_reports']] == manifest['axiom_targets']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
assert all(set(r['axioms']) <= allowed for r in result['axiom_reports'])
source_records = manifest['sources'] + manifest['inputs']
expected_sources = {r['path']: (r['bytes'], r['sha256'], r['git_blob']) for r in source_records}
for key in ['sources_before', 'sources_after', 'snapshot_sources_after']:
    actual = {r['path']: (r['bytes'], r['sha256'], r['git_blob']) for r in result[key]}
    assert actual == expected_sources, key
    assert all(not r.get('source_audit', {}).get('disallowed_tokens') for r in result[key])
for row in source_records:
    data = members[cp + 'project/' + row['path']]
    assert len(data) == row['bytes'] and sha(data) == row['sha256'] and blob(data) == row['git_blob']
contract = members[cp + 'project/review/Row649Contract.lean']
assert sha(contract) == 'a1d483bbdf7909971ebf833919ca9ceba11745ee255ef6ad836d75f6ab7a9177'

expected_labels = ['compiler-version']
for row in manifest['sources']:
    expected_labels += ['compile-' + row['module'], 'kernel-' + row['module']]
expected_labels += ['compile-axiom-audit', 'kernel-axiom-audit']
assert [r['label'] for r in commands] == expected_labels
resource_samples = 0
for number, command in enumerate(commands):
    assert command['index'] == number and command['exit_code'] == 0 and command['status'] == 'passed' and command['failure_reason'] is None
    assert command['timeout_seconds'] == (30 if number == 0 else 300) and command['rss_limit_mib'] == 3500
    assert command['elapsed_seconds'] <= command['timeout_seconds'] + 1
    assert command['peak_sampled_group_rss_bytes'] <= 3500 * 1024 * 1024
    assert set(command['environment']) == {'LANG', 'LC_ALL', 'LEAN_PATH', 'PATH', 'TMPDIR'}
    assert command['environment']['LEAN_PATH'] == command['cwd']
    for key in ['stdout', 'stderr', 'resources']:
        row = command[key]
        data = members[cp + row['path']]
        assert len(data) == row['bytes'] and sha(data) == row['sha256'], (number, key)
    assert command['stderr']['bytes'] == 0
    if command['label'].startswith('compile-'):
        assert command['argv'][1:6] == ['--trust=0', '-j1', '-DElab.async=false', '-DwarningAsError=true', '-M3500']
        if command['label'] != 'compile-axiom-audit':
            assert command['stdout']['bytes'] == 0
    elif command['label'].startswith('kernel-'):
        assert command['argv'][1] == '--verbose' and len(command['argv']) == 3
        expected_name = 'VerificationAxiomAudit' if command['label'] == 'kernel-axiom-audit' else command['label'].removeprefix('kernel-')
        assert command['argv'][2] == expected_name
    for line in members[cp + command['resources']['path']].decode().splitlines():
        sample = json.loads(line)
        resource_samples += 1
        values = [v for k, v in sample.items() if 'rss' in k and isinstance(v, int)]
        assert all(v <= 3500 * 1024 * 1024 for v in values)

canonical_index = index(members[cp + 'SHA256SUMS'])
actual_canonical = {name.removeprefix(cp) for name in members if name.startswith(cp) and not name.endswith('/SHA256SUMS')}
assert set(canonical_index) == actual_canonical
for name, expected in canonical_index.items():
    assert sha(members[cp + name]) == expected
for row in result['objects']:
    data = members[cp + 'project/' + row['path']]
    assert len(data) == row['bytes'] and sha(data) == row['sha256']
assert len(result['objects']) == 30
assert reconstruction['original_generated_manifest_sha256'] == '1541c3936f26267955d9c41107322f49a5fe14b04474cddaf412aad6c57cd2cb'
original_manifests = [data for name, data in members.items() if name.endswith('row649-generated-manifest.json') and 'new-original-reconstruction' in name]
assert len(original_manifests) == 1 and sha(original_manifests[0]) == reconstruction['original_generated_manifest_sha256']
assert reconstruction['canonical_exit_code'] == 0 and reconstruction['canonical_modules'] == 29 and reconstruction['canonical_axiom_targets'] == 45
assert reconstruction['split']['midpoint_prefix_actions'] == 304 and reconstruction['split']['primitive_fuels'].count(16) == 2
assert reconstruction['run_kind'] == 'NEW_HOSTED_RECONSTRUCTION' and reconstruction['prior_archive_recovered'] is False

summary = {
    'session_id': 'sess-20261214-0603-7a76', 'observed_utc': datetime.now(timezone.utc).isoformat(),
    'status': 'ACCEPTED_EXACT_ORIGINAL_ROW649', 'publication_commit': COMMIT, 'publication_path': PREFIX,
    'archive_sha256': ARCHIVE, 'archive_git_blob': blob(compressed), 'archive_bytes': len(compressed),
    'gzip_crc_and_trailer_verified': True, 'archive_members': len(members),
    'publication_files_verified': len(published), 'canonical_index_entries_verified': len(canonical_index),
    'directly_readable_lean_sources_verified': len(lean_index), 'frozen_modules': 29,
    'commands_passed': 61, 'raw_command_files_verified': 183, 'resource_samples_verified': resource_samples,
    'named_axiom_reports': 45, 'allowed_axioms': sorted(allowed), 'compiled_objects_verified': len(result['objects']),
    'max_command_seconds': max(c['elapsed_seconds'] for c in commands),
    'max_sampled_group_rss_bytes': max(c['peak_sampled_group_rss_bytes'] for c in commands),
    'canonical_result_sha256': RESULT, 'source_manifest_sha256': result['source_manifest_sha256'],
    'runner_sha256': RUNNER, 'runtime_manifest_sha256': RUNTIME,
    'source_snapshot_bindings_verified': True, 'exact_contract_sha256': sha(contract),
    'prior_failed_history_reclassified': False, 'independent_lean_rerun': False,
    'whole_H3_verdict': None, 'stock_checker_verdict': None, 'upstream_publication': None,
}
(OUTPUT / 'acceptance.json').write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
inventory = [{'path': name, 'bytes': len(data), 'sha256': sha(data), 'git_blob': blob(data)} for name, data in sorted(members.items())]
(OUTPUT / 'archive-member-inventory.json').write_text(json.dumps(inventory, indent=2, sort_keys=True) + '\n')
assembly_sources = [row for row in manifest['sources'] if row['path'].startswith('lemmas/E1052Session7a76/Row649/')]
assert len(assembly_sources) == 25
(OUTPUT / 'assembly-sources.json').write_text(json.dumps(assembly_sources, indent=2, sort_keys=True) + '\n')
print(json.dumps(summary, sort_keys=True))
