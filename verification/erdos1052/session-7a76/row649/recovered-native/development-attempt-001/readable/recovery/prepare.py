#!/usr/bin/env python3
"""Archive observed pre-outage row649 evidence without executing Lean."""
import base64
from datetime import datetime, timezone
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile

ROOT = Path('/workspace/scratch/0a03c6b9bb35')
ROW = ROOT / 'row649'
ORIGINAL = ROW / 'development-attempt-001'
OUT = Path(__file__).resolve().parent
PUBLICATION = OUT / 'publication'
REMOTE = 'verification/erdos1052/session-7a76/row649/recovered-native/development-attempt-001'
SESSION = 'sess-20261214-0603-7a76'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def utc():
    return datetime.now(timezone.utc).isoformat()


def bind(data):
    return {'bytes': len(data), 'sha256': sha(data),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def main():
    assert not PUBLICATION.exists(), 'Refusing to replace a previous recovery publication'
    started = utc()
    index_data = (ORIGINAL / 'failure-archive-index.json').read_bytes()
    assert sha(index_data) == 'd0725138eaed40f4ca2c3c81e159d93593547c381a6780e5e4ecd978083630e6'
    legacy_index = json.loads(index_data)
    expected = {item['path']: item for item in legacy_index['files']}
    original_paths = sorted(p for p in ORIGINAL.rglob('*') if p.is_file())
    assert {str(p.relative_to(ORIGINAL)) for p in original_paths} == set(expected) | {'failure-archive-index.json'}
    assert len(original_paths) == 75 and len(expected) == 74

    payload = {}
    observations = []

    def capture(path, destination, category):
        assert path.is_file() and not path.is_symlink(), str(path)
        before = path.stat()
        data = path.read_bytes()
        after = path.stat()
        assert before.st_size == after.st_size == len(data)
        assert before.st_mtime_ns == after.st_mtime_ns
        assert destination not in payload
        payload[destination] = data
        observations.append({'archive_path': destination, 'source_path': str(path),
                             'category': category, 'mtime_ns_observed': after.st_mtime_ns,
                             **bind(data)})
        return data

    for path in original_paths:
        relative = str(path.relative_to(ORIGINAL))
        data = capture(path, 'development-attempt-001/' + relative, 'original preserved snapshot')
        if relative in expected:
            assert len(data) == expected[relative]['bytes'] and sha(data) == expected[relative]['sha256']

    receipt = json.loads(payload['development-attempt-001/development-receipts.json'])
    assert receipt['status'] == 'failed'
    assert len(receipt['commands']) == 14
    failed = receipt['commands'][-1]
    assert failed['label'] == 'compile-Segment09' and failed['exit_code'] == -9
    assert failed['status'] == 'failed' and not failed.get('timed_out', False)
    assert failed['source_sha256'] == 'eaed0bc34828392f9f5d25b6e5f6ef3af94c1c6ef81c2e7afc8fa540da5bf1f8'
    for item in receipt['commands']:
        for stream in ['stdout', 'stderr']:
            data = payload['development-attempt-001/' + item[stream]]
            assert sha(data) == item[stream + '_sha256']
        if 'source' in item:
            assert sha(payload['development-attempt-001/' + item['source']]) == item['source_sha256']
    assert sha(payload['development-attempt-001/row649-generated-manifest.json']) == '1541c3936f26267955d9c41107322f49a5fe14b04474cddaf412aad6c57cd2cb'

    for name in ['GenerateMidpoint09.lean', 'midpoint-generation.stdout', 'midpoint-generation.stderr']:
        capture(ROW / name, 'postfailure-observed/' + name, 'observed unresolved midpoint attempt')
    assert payload['postfailure-observed/midpoint-generation.stdout'] == b''
    assert payload['postfailure-observed/midpoint-generation.stderr'] == b''
    assert not (ROW / 'midpoint09.json').exists()
    assert not (ROW / 'midpoint-generation-receipt.json').exists()
    for path in sorted((ROW / 'review').iterdir()):
        if path.is_file():
            capture(path, 'postfailure-observed/review/' + path.name, 'recovered static review, not a Lean gate')

    reuse = json.loads(payload['development-attempt-001/development-dependency-reuse.json'])
    base_binding = next(item for item in reuse['objects'] if item['path'] == 'PureNumericDefault.olean')
    data = capture(ROW / 'PureNumericDefault.olean', 'reused-dependency-objects/PureNumericDefault.olean',
                   'separately recovered object, bound by original development reuse receipt')
    assert len(data) == base_binding['bytes'] and sha(data) == base_binding['sha256']
    data = capture(ROOT / 'row607/evidence/run-001/result.json', 'referenced-row607-reuse-receipt/result.json',
                   'row607 result supporting development dependency reuse only')
    assert sha(data) == reuse['receipt_sha256']
    assert json.loads(data)['status'] == 'passed'

    process = subprocess.run(['ps', '-eo', 'pid,ppid,pgid,sid,comm'], check=True, capture_output=True)
    payload['recovery/process-observation.stdout'] = process.stdout
    payload['recovery/process-observation.stderr'] = process.stderr
    process_observation = {
        'observed_utc': utc(), 'argv': ['ps', '-eo', 'pid,ppid,pgid,sid,comm'],
        'exit_code': process.returncode, 'pid_namespace': os.readlink('/proc/self/ns/pid'),
        'interpretation': 'Only this invocation namespace is visible. This does not establish the fate of old executor processes.'}
    session_poll = {
        'kind': 'conversation tool result, recorded verbatim', 'session_id': 77478,
        'command': {'tool': 'write_stdin', 'chars': '', 'yield_time_ms': 1000},
        'result': 'write_stdin failed: Unified exec process failed: exec-server transport disconnected; failed to resume exec-server session: recovery timed out after 45s',
        'process_exit_code': None,
        'interpretation': 'No old process completion result was recovered; this is not a Lean failure or success receipt.'}
    payload['recovery/old-session-poll.json'] = json_bytes(session_poll)
    payload['recovery/process-observation.json'] = json_bytes(process_observation)

    report = {
        'session_id': SESSION, 'row': 649, 'claim_commit': '084e604b6df703548e387a6c533425f8db8548c4',
        'status': 'RECOVERED_EXACT_FAILED_NATIVE_ATTEMPT', 'started_utc': started, 'observed_utc': utc(),
        'original_snapshot': {'files': len(original_paths), 'indexed_files': len(expected),
                              'bytes': sum(len(value) for key, value in payload.items() if key.startswith('development-attempt-001/')),
                              'index_sha256': sha(index_data), 'all_recorded_hashes_match': True,
                              'exact_file_set_matches': True, 'sources_modified': False},
        'original_result': {'status': 'failed', 'commands': 14, 'passed_commands': 13,
                            'passing_proof_compiles': ['Cursors'] + [f'Segment{i:02}' for i in range(9)],
                            'failed_command': failed, 'failure_cause': 'unknown',
                            'measured_rss': None, 'rss_measurements_recorded': False,
                            'canonical_native_replay': 'not performed for row649 in this attempt'},
        'unresolved_midpoint': {'generator_preserved': True, 'stdout_bytes': 0, 'stderr_bytes': 0,
                               'midpoint09_json_present': False, 'completion_receipt_present': False,
                               'process_exit_code': None, 'success_inferred': False,
                               'old_tool_session_result': session_poll},
        'dependency_object': {'original_snapshot_included_base_olean': False,
                              'separately_recovered_base_olean': base_binding,
                              'scope': 'Original receipt-authenticated reuse for development; no new verification inferred.'},
        'process_observation': process_observation,
        'recovery_operations': ['Read and hash exact existing files', 'Read current isolated process namespace',
                                'Package copies and immutable input bytes; no Lean execution'],
        'hosted_run_relationship': 'The hosted reconstruction remains a distinct new run. This later recovery does not alter its frozen inputs or retroactively authenticate any new proof result.',
        'proof_acceptance': False, 'stock_checker_verdict': None, 'upstream_publication': None,
    }
    payload['recovery/recovery-report.json'] = json_bytes(report)
    payload['recovery/recovered-file-bindings.json'] = json_bytes(observations)
    payload['recovery/prepare.py'] = Path(__file__).read_bytes()
    payload['recovery/README.md'] = ('''# Recovered original row649 native failure

This archive preserves the exact 74 files listed in the pre-outage failure index, plus that unchanged index itself. Every recorded length and SHA256 was verified, and all original command stream/source hashes match. No Lean command was rerun during recovery.

The original development attempt remains failed: Cursors and Segment00 through Segment08 compiled, then Segment09 exited with signal 9 after 21.330593 seconds. Its output streams are empty, no timeout fired, and no RSS samples were recorded. The cause is unknown.

Postfailure files are separated explicitly. The midpoint generator and empty streams survived; midpoint09.json and a completion receipt do not exist. Resuming the old tool session failed at the executor transport layer, so its process exit status remains unknown. The current process listing sees only the new invocation namespace.

The original snapshot omitted the top-level reused PureNumericDefault.olean. The recovered object is included separately and matches the exact original dependency-reuse receipt. The referenced successful row607 receipt authenticates that reuse only; it is not a verification result for row649.

The hosted reconstruction is a distinct new run. This recovered archive does not modify its frozen controls or constitute row649 proof acceptance. All original source and evidence files remain unchanged on disk.
''').encode()
    source_inventory = [{'path': key, **bind(value)} for key, value in sorted(payload.items())]
    payload['recovery/archive-member-index.json'] = json_bytes(source_inventory)

    PUBLICATION.mkdir()
    archive_path = PUBLICATION / 'native-failure-complete.tar.gz'
    with archive_path.open('wb') as raw, gzip.GzipFile(fileobj=raw, mode='wb', filename='', mtime=0, compresslevel=9) as compressed:
        with tarfile.open(fileobj=compressed, mode='w|') as archive:
            for name, data in sorted(payload.items()):
                member = tarfile.TarInfo(name)
                member.size = len(data)
                member.mode = 0o644
                member.mtime = 0
                member.uid = member.gid = 0
                member.uname = member.gname = ''
                archive.addfile(member, io.BytesIO(data))
    with tarfile.open(archive_path, 'r:gz') as archive:
        members = archive.getmembers()
        assert {item.name for item in members} == set(payload)
        for member in members:
            assert member.isfile()
            assert archive.extractfile(member).read() == payload[member.name]

    # Publish all textual original sources, raw streams and receipts directly.
    # Objects remain complete in the archive, without making duplicate files.
    for name, data in payload.items():
        if name.endswith('.olean'):
            continue
        destination = PUBLICATION / 'readable' / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
    (PUBLICATION / 'recovery-report.json').write_bytes(payload['recovery/recovery-report.json'])
    archive_record = {'path': archive_path.name, **bind(archive_path.read_bytes()),
                      'members': len(payload), 'member_bytes': sum(map(len, payload.values())),
                      'roundtrip_every_member_verified': True,
                      'scope': 'Original failed row649 native attempt plus separately labeled recovered supplemental files.'}
    (PUBLICATION / 'archive.json').write_bytes(json_bytes(archive_record))
    original_unchanged = all(path.read_bytes() == payload['development-attempt-001/' + str(path.relative_to(ORIGINAL))]
                             for path in original_paths)
    assert original_unchanged
    files = sorted(path for path in PUBLICATION.rglob('*') if path.is_file())
    (PUBLICATION / 'SHA256SUMS').write_text(''.join(sha(path.read_bytes()) + '  ' + str(path.relative_to(PUBLICATION)) + '\n' for path in files))
    entries = []
    for path in sorted(p for p in PUBLICATION.rglob('*') if p.is_file()):
        data = path.read_bytes()
        try:
            content, encoding = data.decode('utf-8'), 'utf-8'
        except UnicodeDecodeError:
            content, encoding = base64.b64encode(data).decode(), 'base64'
        entries.append({'path': REMOTE + '/' + str(path.relative_to(PUBLICATION)), 'local_path': str(path),
                        'mode': '100644', 'type': 'blob', **bind(data), 'encoding': encoding, 'content': content})
    pack = {'repository_full_name': 'tharunekam/math-work', 'session_id': SESSION,
            'remote_prefix': REMOTE, 'archive': archive_record, 'original_unchanged_after_packaging': True,
            'entries': entries}
    pack_path = OUT / 'git-data-pack.json'
    pack_path.write_bytes(json_bytes(pack))
    manifest = {key: value for key, value in pack.items() if key != 'entries'}
    manifest['entries'] = [{key: value for key, value in entry.items() if key != 'content'} for entry in entries]
    manifest['pack'] = {'local_path': str(pack_path), **bind(pack_path.read_bytes())}
    (OUT / 'git-data-manifest.json').write_bytes(json_bytes(manifest))
    print(json.dumps({'status': 'recovered', 'archive': archive_record, 'publication_files': len(entries),
                      'git_data_pack': str(pack_path), 'git_data_pack_bytes': pack_path.stat().st_size,
                      'git_data_pack_sha256': sha(pack_path.read_bytes()),
                      'manifest': str(OUT / 'git-data-manifest.json'), 'free_bytes': shutil.disk_usage(OUT).free}, indent=2))


if __name__ == '__main__':
    main()
