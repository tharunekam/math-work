"""Replay the four direct dependents against an immutable upstream commit containing R1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args], text=True).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--checker', required=True, type=Path)
    p.add_argument('--canonical-commit', required=True)
    p.add_argument('--formal', required=True, type=Path)
    p.add_argument('--manifest', required=True, type=Path)
    p.add_argument('--evidence-root', required=True, type=Path)
    p.add_argument('--results', required=True, type=Path)
    args = p.parse_args()
    checker, formal, results = (path.resolve() for path in (args.checker, args.formal, args.results))
    results.mkdir(parents=True, exist_ok=True)
    if any(results.iterdir()):
        p.error('select an empty results directory')
    report = {'checker': args.canonical_commit, 'canonical_prerequisite_landed': False,
              'accepted': False, 'official_publication': False, 'children': []}
    try:
        require(re.fullmatch(r'[a-f0-9]{40}', args.canonical_commit), 'expected full upstream commit')
        require(git(checker, 'rev-parse', 'HEAD') == args.canonical_commit, 'wrong canonical checkout')
        origin = git(checker, 'remote', 'get-url', 'origin').removesuffix('.git')
        require(origin == 'https://github.com/lefttosolve2/open-math-agents', 'wrong canonical origin')
        held = json.loads(args.manifest.read_bytes())
        parent = held['prerequisite']
        require(parent['path'] == 'reductions/oeis-a401119.R1.lean', 'wrong parent')
        tracked = git(checker, 'ls-tree', 'HEAD', '--', parent['path']).split()
        require(len(tracked) == 4 and tracked[2] == parent['git_blob'], 'parent absent from upstream or different blob')
        require(digest(checker / parent['path']) == parent['sha256'], 'canonical parent bytes differ')
        report.update(canonical_prerequisite_landed=True, parent_blob=parent['git_blob'], parent_sha256=parent['sha256'])
        children = held['children']
        expected = {f'proofs/oeis-a401119.R1.H{k}.lean' for k in range(1, 4)}
        expected.add('reductions/oeis-a401119.R1.H4.R1.lean')
        require(len(children) == 4 and {row['path'] for row in children} == expected, 'unexpected set of direct dependents')
        paths = [row['path'] for row in children]
        occupied = {line.partition('\t')[2] for line in git(checker, 'ls-tree', 'HEAD', '--', *paths).splitlines()}
        report['already_occupied'] = sorted(occupied)
        require(not git(checker, 'status', '--porcelain', '--', 'tools', 'data', 'statements', 'reductions', *paths),
                'canonical checkout has modified or extra inputs')
        formal_commit = json.loads((checker / 'data/catalog.json').read_bytes())['meta']['upstreamCommit']
        require(git(formal, 'rev-parse', 'HEAD') == formal_commit, 'wrong formal-conjectures pin')
        require(not git(formal, 'diff', 'HEAD', '--name-only'), 'formal-conjectures has modified tracked inputs')
        report.update(formal=formal_commit, toolchain=(formal / 'lean-toolchain').read_text().strip())
        env = {k: v for k, v in os.environ.items() if not k.startswith(('OMA_', 'GH_', 'GITHUB_', 'ACTIONS_'))}
        env['OMA_FC'] = str(formal)
        for row in children:
            rel = row['path']
            if rel in occupied:
                continue
            source_root = args.evidence_root.resolve()
            source = source_root / row['source_path']
            require(source.resolve().is_relative_to(source_root), 'source outside evidence tree')
            require(not source.is_symlink() and digest(source) == row['source_sha256'], 'candidate digest differs: ' + rel)
            target = checker / rel
            require(not target.exists() and not target.is_symlink(), 'unexpected file in clean candidate slot: ' + rel)
            target.parent.mkdir(exist_ok=True)
            target.write_bytes(source.read_bytes())
            folder = results / target.stem
            folder.mkdir()
            verdict = folder / 'verdict.json'
            command = ['bash', 'tools/check.sh', rel, str(verdict)]
            with (folder / 'stdout').open('wb') as out, (folder / 'stderr').open('wb') as err:
                rc = subprocess.run(command, cwd=checker, env=env, stdout=out, stderr=err).returncode
            expected_verdict = dict(row['expected_verdict'], file=rel, ok=True, verdict='accepted', prerequisite=parent['path'])
            try:
                raw = json.loads(verdict.read_bytes())
                verdict_hash = digest(verdict)
            except (OSError, ValueError):
                raw, verdict_hash = {}, None
            intact = digest(target) == row['source_sha256']
            parent_staged = formal / 'OMAReductions/R_oeis_a401119_R1.lean'
            parent_intact = parent_staged.is_file() and digest(parent_staged) == parent['sha256']
            ok = rc == 0 and intact and parent_intact and all(raw.get(k) == v for k, v in expected_verdict.items())
            report['children'].append({'file': rel, 'source_sha256': digest(target), 'raw_sha256': verdict_hash,
                                       'command': command, 'exit_code': rc, 'accepted': ok,
                                       'source_intact': intact, 'prerequisite_intact': parent_intact})
        report['accepted'] = bool(report['children']) and all(row['accepted'] for row in report['children'])
        return 0 if report['accepted'] else 1
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        report['error'] = str(exc)
        return 1
    finally:
        (results / 'result.json').write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps(report, indent=2))


if __name__ == '__main__':
    sys.exit(main())
