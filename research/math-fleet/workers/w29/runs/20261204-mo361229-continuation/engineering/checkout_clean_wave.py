"""Restore the exact clean submission commit and compare it with the registered filing manifest."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('request', type=Path)
    parser.add_argument('repository', type=Path)
    parser.add_argument('receipt', type=Path)
    args = parser.parse_args()
    packet = json.loads(args.request.read_bytes())
    raw = base64.b64decode(packet.pop('git_bundle_base64'), validate=True)
    if len(raw) != packet['bundle_bytes'] or hashlib.sha256(raw).hexdigest() != packet['bundle_sha256']:
        raise SystemExit('The clean submission bundle differs from its registered digest.')
    def git(*command):
        return subprocess.check_output(['git', '-C', args.repository, *command]).decode().strip()
    if git('rev-parse', 'HEAD') != packet['base'] or git('status', '--porcelain'):
        raise SystemExit('The checkout must start clean at the pinned upstream commit.')
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'submission.bundle'
        path.write_bytes(raw)
        git('bundle', 'verify', str(path))
        ref = 'refs/heads/' + packet['branch']
        if git('bundle', 'list-heads', str(path)) != packet['head'] + ' ' + ref:
            raise SystemExit('The Git bundle does not advertise the registered branch.')
        git('fetch', str(path), ref + ':' + ref)
    git('switch', packet['branch'])
    if git('rev-parse', 'HEAD') != packet['head'] or git('rev-parse', 'HEAD^{tree}') != packet['tree']:
        raise SystemExit('The restored commit or tree differs from the registered submission.')
    verify = Path(__file__).with_name('verify_submission_tree.py')
    report = json.loads(subprocess.check_output([
        sys.executable, verify, '--repository', args.repository, '--base', packet['base'],
        '--head', packet['head'], '--wave', str(packet['wave']),
    ]))
    if any(packet[k] != value for k, value in report.items()) or git('status', '--porcelain'):
        raise SystemExit('The checked tree differs from the original submission or has local changes.')
    packet['clean_worktree_before_checker'] = True
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(packet, indent=2) + '\n')
    print(json.dumps(packet, indent=2))


if __name__ == '__main__':
    main()
