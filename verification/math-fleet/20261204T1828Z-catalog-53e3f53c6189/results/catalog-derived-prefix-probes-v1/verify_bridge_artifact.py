#!/usr/bin/env python3
"""Verify exact downloaded helper evidence; this does not execute Lean.
The 512 MB expanded-data cap accommodates the checked immutable RUP trie objects.
The caller supplies downloaded ARCHIVE_BYTES in memory; all identity/hash gates remain unchanged.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import zipfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--observation', type=Path, required=True)
    parser.add_argument('--packet', type=Path, required=True)
    args = parser.parse_args()
    root = args.observation
    metadata = json.loads((root / 'artifacts.json').read_text())['artifacts']
    assert len(metadata) == 1
    artifact = metadata[0]
    raw_zip = ARCHIVE_BYTES
    assert len(raw_zip) == artifact['size_in_bytes']
    assert 'sha256:' + sha(raw_zip) == artifact['digest']
    receipt_bytes = (root / 'recovered/research-helper-receipt.json').read_bytes()
    receipt = json.loads(receipt_bytes)
    run = json.loads((root / 'run.json').read_text())
    assert artifact['workflow_run']['id'] == run['id']
    assert artifact['workflow_run']['head_sha'] == run['head_sha'] == receipt['evidence_commit']
    assert artifact['workflow_run']['head_branch'] == run['head_branch']
    members = []
    with zipfile.ZipFile(__import__('io').BytesIO(ARCHIVE_BYTES)) as z:
        infos = z.infolist()
        assert len(infos) <= 200 and sum(i.file_size for i in infos) <= 512_000_000
        seen = set()
        for info in infos:
            p = PurePosixPath(info.filename)
            assert not p.is_absolute() and '..' not in p.parts and '\\' not in info.filename
            assert not info.is_dir() and info.filename not in seen
            seen.add(info.filename)
            data = z.read(info)
            assert len(data) == info.file_size
            members.append({'path': info.filename, 'bytes': len(data), 'sha256': sha(data)})
        table = {r['path']: r for r in members}
        assert z.read('research-helper-receipt.json') == receipt_bytes
        assert z.read('final-receipt.stdout.log') == receipt_bytes
        before = json.loads(z.read('research-helper-receipt.before-finalizer.json'))
        changed = sorted(k for k in set(before) | set(receipt) if before.get(k) != receipt.get(k))
        assert set(changed) <= {'created_utc'}, changed
        assert z.read('helper-request.json') == (args.packet / 'helper-request.json').read_bytes()
        assert z.read('run_hosted.py') == (args.packet / 'run_hosted.py').read_bytes()
        assert z.read('run_hosted.sh') == (args.packet / 'run_hosted.sh').read_bytes()
        assert json.loads(z.read('compile-ledger.json')) == receipt['compile_ledger']
        rows = receipt['compile_ledger']['modules'] + [receipt['compile_ledger']['audit']]
        passed, failed, skipped = [], [], []
        for row in rows:
            name = row['module']
            source = name + '.lean' if name == 'A214294IndependentHelperAudit' else 'source/' + name + '.lean'
            assert table[source]['sha256'] == row['source_sha256']
            assert table[name + '.jsonl']['sha256'] == row['stdout_sha256']
            assert table[name + '.stderr.log']['sha256'] == row['stderr_sha256']
            binary = 'build/' + name + '.olean'
            if row['kernel_compile_success'] is True:
                assert row['exit_code'] == 0 and row['stopped_for'] is None
                assert table[binary]['sha256'] == row['olean_sha256']
                passed.append(name)
            else:
                assert binary not in table and 'olean_sha256' not in row
                (skipped if row.get('scheduler_action') == 'skip' else failed).append(name)
    result = {
        'kind': 'actual_helper_artifact_integrity_review', 'integrity_passed': True,
        'run_id': run['id'], 'commit': run['head_sha'], 'artifact_id': artifact['id'],
        'zip_bytes': len(raw_zip), 'zip_sha256': sha(raw_zip),
        'raw_receipt_bytes': len(receipt_bytes), 'raw_receipt_sha256': sha(receipt_bytes),
        'exact_console_receipt_matches_artifact': True,
        'pre_finalizer_difference_fields': changed,
        'request_driver_shell_match_frozen_packet': True,
        'compile_ledger_exactly_matches': True,
        'all_source_and_stdout_stderr_hashes_match': True,
        'all_successful_olean_hashes_match': True,
        'failed_or_skipped_modules_have_no_olean': True,
        'compiled_modules_including_audit': passed, 'failed_modules': failed, 'skipped_modules': skipped,
        'hosted_helper_check_passed': receipt['helper_check_passed'],
        'audit_scope': receipt.get('diagnostic_audit_scope', 'all_modules'),
        'axiom_report_count': len(receipt['axioms']),
        'fresh_checker_executed_by_reader': False,
        'official_checked': False, 'full_root_accepted': False, 'publication_ready': False,
        'files': members, 'reviewer_script_sha256': sha(Path(__file__).read_bytes()),
    }
    out = root / 'artifact-integrity.json'
    data = (json.dumps(result, indent=2) + '\n').encode()
    assert not out.exists() or out.read_bytes() == data
    out.write_bytes(data)
    print(json.dumps({k:v for k,v in result.items() if k != 'files'}, indent=2))


if __name__ == '__main__':
    main()
