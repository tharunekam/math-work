"""Verify one actual submission commit against its upstream base and the registered filing manifest."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--base', required=True)
    parser.add_argument('--head', required=True)
    parser.add_argument('--wave', type=int, required=True, choices=(1, 2, 3, 4))
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    layout = json.loads((root / 'reduction-candidate/filing-layout.json').read_text())
    registry = json.loads((root / 'receipts/official-registration/fourteen-file-static-lint.json').read_text())['files']
    rows = {r['upstream_path']: r for r in layout['files']}

    def git(*command):
        return subprocess.check_output(['git', '-C', args.repository, *command])
    base = git('rev-parse', '--verify', args.base + '^{commit}').decode().strip()
    head = git('rev-parse', '--verify', args.head + '^{commit}').decode().strip()
    if subprocess.run(['git', '-C', args.repository, 'merge-base', '--is-ancestor', base, head]).returncode != 0:
        raise SystemExit('The specified upstream base is not an ancestor of the submission.')
    statement = layout['root_statement']
    for ref in (base, head):
        if git('rev-parse', ref + ':' + statement).decode().strip() != layout['root_statement_git_blob']:
            raise SystemExit('Original statement differs at ' + ref)
    fields = git('diff-tree', '--no-commit-id', '--no-renames', '--name-status', '-r', '-z', base, head).split(b'\0')
    if fields[-1:] != [b''] or len(fields) % 2 != 1:
        raise SystemExit('Unexpected Git name/status record format.')
    changes = dict(zip((v.decode() for v in fields[1:-1:2]), (v.decode() for v in fields[:-1:2])))
    allowed = {p for p, r in rows.items() if r['wave'] == args.wave}
    if not changes or set(changes) - allowed or any(op != 'A' for op in changes.values()):
        raise SystemExit('Submission contains an unexpected change or no new Lean file.')
    checked = set()
    for target in sorted(allowed):
        # Some files can already have landed in an earlier accepted partial batch.
        path = target
        while path != statement:
            if path in checked:
                break
            row = rows[path]
            source = git('show', head + ':' + path)
            if len(source) != row['bytes'] or hashlib.sha256(source).hexdigest() != row['sha256']:
                raise SystemExit('The submitted file or a required ancestor differs: ' + path)
            checked.add(path)
            path = registry[path]['stock_lint']['prerequisite']
    print(json.dumps({'wave': args.wave, 'base': base, 'head': head, 'statement_git_blob': layout['root_statement_git_blob'],
                      'additions': sorted(changes), 'verified_submission_and_ancestors': sorted(checked)}, indent=2))


if __name__ == '__main__':
    main()
