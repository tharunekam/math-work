"""Compare all fourteen checked-in candidate sources to one immutable upstream Git tree."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--ref', required=True, help='A freshly fetched upstream main commit, or a tree for a dry run.')
    parser.add_argument('--require-complete', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1] / 'reduction-candidate'
    layout = json.loads((root / 'filing-layout.json').read_text())

    def git(*parts):
        return subprocess.check_output(['git', '-C', args.repository, *parts])

    tree = git('rev-parse', '--verify', args.ref + '^{tree}').decode().strip()
    statement = layout['root_statement']
    observed_statement = git('rev-parse', tree + ':' + statement).decode().strip()
    if observed_statement != layout['root_statement_git_blob']:
        raise SystemExit('The registered statement changed at the selected upstream revision.')

    paths = {row['upstream_path'] for row in layout['files']}
    if (len(paths) != 14 or len(layout['files']) != 14
            or sum(path.startswith('reductions/') for path in paths) != 5
            or sum(path.startswith('proofs/') for path in paths) != 9):
        raise SystemExit('Expected five distinct reductions and nine distinct proofs in the filing manifest.')

    observed = {}
    for directory in ('proofs', 'reductions'):
        for record in git('ls-tree', '-z', tree + ':' + directory).split(b'\0'):
            if not record:
                continue
            header, filename = record.split(b'\t', 1)
            if filename.startswith((Path(statement).stem + '.').encode()):
                mode, kind, oid = header.decode().split()
                observed[directory + '/' + filename.decode()] = (mode, kind, oid)

    files = {}
    for row in layout['files']:
        path = row['upstream_path']
        raw = (root / row['source']).read_bytes()
        if len(raw) != row['bytes'] or hashlib.sha256(raw).hexdigest() != row['sha256']:
            raise SystemExit('Candidate file differs from its manifest: ' + path)
        expected = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
        actual = observed.get(path)
        state = ('absent' if actual is None else
                 'exact' if actual == ('100644', 'blob', expected) else 'different')
        files[path] = {'wave': row['wave'], 'state': state, 'expected_blob': expected,
                       'observed_blob': actual[2] if actual else None}
    counts = Counter(f['state'] for f in files.values())
    complete = counts['exact'] == len(files)
    print(json.dumps({'ref': args.ref, 'tree': tree, 'statement_blob': observed_statement,
                      'counts': dict(counts), 'all_exact': complete, 'files': files,
                      'other_paths_for_same_problem': sorted(observed.keys() - files.keys())}, indent=2))
    return int(args.require_complete and not complete)


if __name__ == '__main__':
    raise SystemExit(main())
