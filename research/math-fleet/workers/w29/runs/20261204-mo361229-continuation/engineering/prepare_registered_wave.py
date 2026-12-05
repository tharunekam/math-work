"""Identify the exact Lean additions for one filing wave on a specified upstream tip.

With --output, create a patch and copy its Lean inputs into a new directory.
The tool never changes the upstream checkout or publishes anything.
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

def git(repository, *args, check=True):
    return subprocess.run(['git', '-C', str(repository), *args], capture_output=True, check=check)

def blob(repository, revision, filename):
    result = git(repository, 'rev-parse', '--verify', revision + ':' + filename, check=False)
    return result.stdout.decode().strip() if result.returncode == 0 else None

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--base', required=True, help='upstream main commit or fetched ref')
    parser.add_argument('--wave', required=True, type=int, choices=range(1, 5))
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1] / 'reduction-candidate'
    layout = json.loads((root / 'filing-layout.json').read_text())
    commit = git(args.upstream, 'rev-parse', '--verify', args.base + '^{commit}').stdout.decode().strip()
    if blob(args.upstream, commit, layout['root_statement']) != layout['root_statement_git_blob']:
        raise SystemExit('The registered root source changed. Recheck the corresponding statement.')
    by_path = {r['upstream_path']: r for r in layout['files']}
    def input_bytes(row):
        raw = (root / row['source']).read_bytes()
        if hashlib.sha256(raw).hexdigest() != row['sha256']:
            raise SystemExit('Candidate differs from the layout: ' + row['upstream_path'])
        return raw
    rows = [r for r in layout['files'] if r['wave'] == args.wave]
    additions = []
    already = []
    for row in rows:
        target = row['upstream_path']
        raw = input_bytes(row)
        actual = blob(args.upstream, commit, target)
        githash = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
        if actual is not None:
            if actual != githash:
                raise SystemExit('Different upstream source already occupies ' + target)
            already.append(target)
            continue
        immediate = re.search(r'^(?:proofs|reductions)/(.+\.R\d+)\.H[1-4](?:\.R\d+)?\.lean$', target)
        if immediate:
            parent = 'reductions/' + immediate[1] + '.lean'
            # A proof may accompany its own reduction in the same batch. Every
            # other import resolves against main before that batch is processed.
            parent_in_batch = target.startswith('proofs/') and any(r['upstream_path'] == parent for r in rows)
            if not parent_in_batch:
                parent_bytes = input_bytes(by_path[parent])
                upstream = git(args.upstream, 'show', commit + ':' + parent, check=False)
                if upstream.returncode or upstream.stdout != parent_bytes:
                    raise SystemExit('Wait for the matching upstream prerequisite ' + parent)
        additions.append((target, raw, githash))
    print(json.dumps({'upstream_base': commit, 'wave': args.wave, 'additions': [p for p, _, _ in additions],
                      'already_landed_exactly': already}, indent=2))
    if args.output is None:
        return
    args.output.mkdir(parents=True, exist_ok=False)
    for name, raw, _ in additions:
        path = args.output / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    # git diff --no-index reads each prospective addition as a normal text file.
    chunks = []
    for name, *_ in additions:
        patch = git(args.output, '-c', 'core.quotePath=false', 'diff', '--no-index', '--', '/dev/null', name, check=False)
        if patch.returncode != 1:
            raise SystemExit('Could not construct patch for ' + name + ': ' + patch.stderr.decode())
        chunks.append(patch.stdout)
    (args.output/'submission.patch').write_bytes(b''.join(chunks))

if __name__ == '__main__':
    main()
