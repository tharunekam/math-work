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
    p.add_argument('--nested', action='store_true', help='verify H4.R1.H1 against both canonical reductions')
    p.add_argument('--nested-reduction', action='store_true', help='verify the H2 reduction against both canonical ancestors')
    args = p.parse_args()
    if args.nested and args.nested_reduction: p.error('select a single later slot')
    later = args.nested or args.nested_reduction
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
        nested = held['next_nested_reduction' if args.nested_reduction else 'separate_prerequisite']
        parents = nested['canonical_parents'] if later else [held['prerequisite']]
        parent = parents[-1]
        expected_parents = ['reductions/oeis-a401119.R1.lean']
        if later:
            expected_parents.append('reductions/oeis-a401119.R1.H4.R1.lean')
        require([entry['path'] for entry in parents] == expected_parents, 'wrong canonical ancestry')
        ancestors = {}
        for ancestor in parents:
            path = ancestor['path']
            tracked = git(checker, 'ls-tree', 'HEAD', '--', path).split()
            require(len(tracked) == 4 and tracked[2] == ancestor['git_blob'], 'canonical ancestor absent or different: ' + path)
            require(digest(checker / path) == ancestor['sha256'], 'canonical ancestor bytes differ: ' + path)
            ancestors[path] = ancestor['git_blob']
        report.update(canonical_prerequisite_landed=True, canonical_ancestors=ancestors,
                      parent_blob=parent['git_blob'], parent_sha256=parent['sha256'])
        if later:
            children = [nested]
            expected = {'reductions/oeis-a401119.R1.H4.R1.H2.R1.lean' if args.nested_reduction else 'proofs/oeis-a401119.R1.H4.R1.H1.lean'}
        else:
            children = held['children']
            expected = {f'proofs/oeis-a401119.R1.H{k}.lean' for k in range(1, 4)}
            expected.add('reductions/oeis-a401119.R1.H4.R1.lean')
        require(len(children) == len(expected) and {row['path'] for row in children} == expected, 'unexpected dependent proofs')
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
        if later:
            folder = results / 'ancestry'
            folder.mkdir()
            for ancestor in parents:
                path = ancestor['path']
                prefix = folder / Path(path).stem
                verdict = folder / (prefix.name + '.json')
                with (folder / (prefix.name + '.stdout')).open('wb') as out, (folder / (prefix.name + '.stderr')).open('wb') as err:
                    rc = subprocess.run(['bash', 'tools/check.sh', path, str(verdict)], cwd=checker, env=env,
                                        stdout=out, stderr=err).returncode
                raw = json.loads(verdict.read_bytes())
                require(rc == 0 and raw.get('ok') is True and raw.get('file') == path and raw.get('verdict') == 'accepted',
                        'canonical ancestor failed the current official checker: ' + path)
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
            parent_intact = True
            for ancestor in parents:
                canonical_stem = Path(ancestor['path']).stem.replace('-', '_').replace('.', '_')
                staged = formal / 'OMAReductions' / ('R_' + canonical_stem + '.lean')
                parent_intact = parent_intact and staged.is_file() and digest(staged) == ancestor['sha256']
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
