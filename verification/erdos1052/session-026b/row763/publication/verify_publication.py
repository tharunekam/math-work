#!/usr/bin/env python3
"""Read back one already-pushed, expected-parent owned checkpoint."""
import argparse, hashlib, json, subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1] / 'e1052-worktree'

def git(*arguments):
    return subprocess.check_output(['git', *arguments], cwd=REPO)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mode', choices=['freeze', 'activate'], required=True)
    parser.add_argument('--commit', required=True)
    parser.add_argument('--api-head', required=True)
    arguments = parser.parse_args()
    assert arguments.commit == arguments.api_head
    plan_path = ROOT / 'publication' / (arguments.mode + '-upload.json')
    plan = json.loads(plan_path.read_text())
    assert git('show', '-s', '--format=%P', arguments.commit).decode().strip() == plan['base_head']
    expected = {row['path']: row for row in plan['identities']}
    changed = git('diff-tree', '--no-commit-id', '--name-only', '-r', arguments.commit).decode().splitlines()
    assert set(changed) <= set(expected), 'Unexpected peer-path modification'
    results = []
    for path, row in expected.items():
        raw = git('show', arguments.commit + ':' + path)
        assert raw == plan['files'][path].encode(), path
        assert len(raw) == row['bytes'] and hashlib.sha256(raw).hexdigest() == row['sha256'], path
        assert git('rev-parse', arguments.commit + ':' + path).decode().strip() == row['git_blob'], path
        results.append({'path': path, 'bytes': len(raw), 'sha256': row['sha256'], 'git_blob': row['git_blob'], 'exact_readback': True})
    report = {'status': 'EXACT_EXPECTED_PARENT_OWNED_PUBLICATION_READBACK_PASS',
              'session_id': 'sess-20261214-0607-026b', 'scope': plan['scope'], 'mode': arguments.mode,
              'commit': arguments.commit, 'expected_parent': plan['base_head'], 'immediate_api_head': arguments.api_head,
              'changed_paths': changed, 'files': results, 'file_count': len(results), 'nonforced_expected_head_cas': True,
              'checked_at_utc': datetime.now(timezone.utc).isoformat(), 'proof_accepted': False}
    destination = ROOT / 'publication' / ('source-freeze-readback.json' if arguments.mode == 'freeze' else 'activation-readback.json')
    destination.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'commit': arguments.commit, 'files': len(results),
                      'report': str(destination), 'report_sha256': hashlib.sha256(destination.read_bytes()).hexdigest()}))

if __name__ == '__main__':
    main()
