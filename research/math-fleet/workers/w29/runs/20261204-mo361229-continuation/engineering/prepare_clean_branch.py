"""Create an exact, reproducible submission branch in a local upstream Git repository."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--base', required=True)
    parser.add_argument('--wave', required=True, type=int, choices=(1, 2, 3, 4))
    parser.add_argument('--research', type=Path, required=True)
    parser.add_argument('--research-ref', required=True)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    scripts = Path(__file__).resolve().parent
    upstream = args.upstream.resolve()
    output = args.output.resolve()
    plan = json.loads(subprocess.check_output([
        sys.executable, scripts / 'prepare_registered_wave.py', '--upstream', upstream,
        '--base', args.base, '--wave', str(args.wave), '--output', output,
    ]))
    if not plan['additions']:
        raise SystemExit('The complete wave already exists on this upstream base.')
    base = plan['upstream_base']
    actor = subprocess.check_output([
        'git', '-C', args.research, 'show', '-s', '--format=%an%x00%ae%x00%at',
        args.research_ref + '^{commit}',
    ]).decode().rstrip('\n').split('\0')
    label = 'MO 361229: ' + {
        1: 'reduce domain transfer to reducedness and component counts',
        2: 'compare the positive-characteristic and arithmetic components',
        3: 'estimate closed-point sums on common integer opens',
        4: 'construct and specialize the integral monic model',
    }[args.wave]
    branch = 'batch/mo-361229-w29-wave-' + str(args.wave) + '-' + base[:12]
    with tempfile.TemporaryDirectory() as private:
        env = os.environ.copy()
        env['GIT_INDEX_FILE'] = str(Path(private) / 'index')
        for identity in ('AUTHOR', 'COMMITTER'):
            env['GIT_' + identity + '_NAME'] = actor[0]
            env['GIT_' + identity + '_EMAIL'] = actor[1]
            env['GIT_' + identity + '_DATE'] = '@' + actor[2] + ' +0000'
        def git(*command):
            return subprocess.check_output(['git', '-C', upstream, *command], env=env)
        git('read-tree', base)
        git('apply', '--cached', '--whitespace=nowarn', str(output / 'submission.patch'))
        tree = git('write-tree', '--missing-ok').decode().strip()
        head = git('commit-tree', tree, '-p', base, '-m', label).decode().strip()
    details = json.loads(subprocess.check_output([
        sys.executable, scripts / 'verify_submission_tree.py', '--repository', upstream,
        '--base', base, '--head', head, '--wave', str(args.wave),
    ]))
    ref = 'refs/heads/' + branch
    existing = subprocess.run(['git', '-C', upstream, 'rev-parse', '--verify', '--quiet', ref], capture_output=True)
    if existing.returncode == 1:
        subprocess.run(['git', '-C', upstream, 'update-ref', ref, head, '0' * 40], check=True)
    elif existing.returncode or existing.stdout.decode().strip() != head:
        raise SystemExit('The local branch already exists at a different commit: ' + branch)
    details.update(tree=tree, branch=branch, research_ref=args.research_ref)
    (output / 'branch.json').write_text(json.dumps(details, indent=2) + '\n')
    print(json.dumps(details, indent=2))


if __name__ == '__main__':
    main()
