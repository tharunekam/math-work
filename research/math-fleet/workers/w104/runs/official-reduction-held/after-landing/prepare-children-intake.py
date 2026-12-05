"""Build a local canonical-publisher append for eligible, landed-parent A401119 direct dependents."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--held', required=True, type=Path)
    p.add_argument('--results', required=True, type=Path)
    p.add_argument('--evidence-root', required=True, type=Path)
    p.add_argument('--upstream', required=True, type=Path)
    p.add_argument('--manifest', required=True, type=Path)
    p.add_argument('--preflight', required=True, type=Path)
    p.add_argument('--output', required=True, type=Path)
    p.add_argument('--run', required=True, type=int)
    p.add_argument('steps', choices=['H1', 'H2', 'H3', 'H4.R1', 'H4.R1.H1', 'H4.R1.H2.R1'], nargs='+', help='slots clear in both queues and main')
    args = p.parse_args()
    held = json.loads(args.held.read_bytes())
    results = json.loads((args.results / 'result.json').read_bytes())
    plan = json.loads(args.manifest.read_bytes())
    require(plan.get('version') == 1 and isinstance(plan.get('files'), list), 'unsupported publisher manifest')
    require(len(set(args.steps)) == len(args.steps), 'duplicate requested step')
    require(len(set(r['path'] for r in plan['files'])) == len(plan['files']), 'publisher manifest path is ambiguous')
    require(results.get('canonical_prerequisite_landed') is True,
            'parent prerequisite has not been verified on upstream main')
    head = results['checker']
    require(re.fullmatch('[a-f0-9]{40}', head), 'expected verified upstream main commit')
    require(re.fullmatch('[a-f0-9]{40}', results['formal']), 'expected verified formal-conjectures commit')
    nested = any(step in {'H4.R1.H1','H4.R1.H2.R1'} for step in args.steps)
    require(not nested or len(args.steps)==1, 'use the independent fresh result for each later slot')
    later_row = held['next_nested_reduction' if args.steps == ['H4.R1.H2.R1'] else 'separate_prerequisite']
    parents = later_row['canonical_parents'] if nested else [held['prerequisite']]
    parent = parents[-1]
    if nested:
        held['children'] = [later_row]
    expected_parents = [('reductions/oeis-a401119.R1.lean','fca9c3e9901d6656f5808efe1e2b0d30591d28d9')]
    if nested:
        expected_parents.append(('reductions/oeis-a401119.R1.H4.R1.lean','9edc65d4499eb62e1b88d041ca71959e2ab76223'))
    require([(entry['path'],entry['git_blob']) for entry in parents] == expected_parents, 'wrong canonical dependency chain')
    require(results['parent_blob'] == parent['git_blob'] and results['parent_sha256'] == parent['sha256'], 'parent receipt differs')
    require(git(args.upstream, 'rev-parse', 'HEAD').decode().strip() == head, 'checkout does not match official verification')
    require(git(args.upstream, 'remote', 'get-url', 'origin').decode().strip().removesuffix('.git') == 'https://github.com/lefttosolve2/open-math-agents', 'wrong upstream repository')
    canonical_parent = git(args.upstream, 'show', head + ':' + parent['path'])
    require(blob(canonical_parent) == parent['git_blob'] and digest(canonical_parent) == parent['sha256'], 'canonical parent differs')
    preflight = json.loads(args.preflight.read_bytes())
    require(preflight.get('parent_verified') is True and preflight.get('owner_prs_surveyed') is True and preflight.get('parent_blob') == parent['git_blob'], 'fresh canonical parent and both filing routes must be verified')
    require(preflight.get('signed_queue', {}).get('live') is True and isinstance(preflight.get('pending', {}).get('earliest'),dict), 'priority queues unavailable')
    if nested:
        for ancestor in parents:
            path = ancestor['path']
            actual = git(args.upstream, 'show', head + ':' + path)
            require(blob(actual) == ancestor['git_blob'] and digest(actual) == ancestor['sha256'], 'canonical ancestor differs: ' + path)
            require(preflight.get('verified_ancestors', {}).get(path) == ancestor['git_blob'], 'ancestor missing from fresh preflight: ' + path)
            require(results.get('canonical_ancestors', {}).get(path) == ancestor['git_blob'], 'ancestor missing from fresh checker receipt: ' + path)
    eligible = {r['path'] for r in preflight['slots'] if r['eligible'] and not r['issues']}
    pending = {}
    existing = {r['path']: r for r in plan['files']}
    sources = {r['path']: r for r in held['children']}
    receipt = {r['file']: r for r in results['children']}
    require(len(sources) == len(held['children']) and len(receipt) == len(results['children']), 'ambiguous proof or verification')
    for step in args.steps:
        stem = 'oeis-a401119.R1.' + step
        path = ('reductions/' if step in {'H4.R1','H4.R1.H2.R1'} else 'proofs/') + stem + '.lean'
        require(path in eligible, 'a current filing or canonical file occupies ' + path)
        source, status = sources[path], receipt[path]
        require(not git(args.upstream, 'ls-tree', head, '--', path), 'occupied upstream slot ' + path)
        raw = (args.results / stem / 'verdict.json').read_bytes()
        source_root = args.evidence_root.resolve()
        source_file = (source_root / source['source_path']).resolve()
        require(source_file.is_relative_to(source_root), 'source outside evidence tree')
        src = source_file.read_bytes()
        require(digest(src) == source['source_sha256'] == status['source_sha256'] and blob(src) == source['source_git_blob'], 'source proof differs ' + path)
        require(status['accepted'] is True and status['exit_code'] == 0 and status['raw_sha256'] == digest(raw), 'official verification did not pass ' + path)
        verdict = json.loads(raw)
        expected = dict(source['expected_verdict'], ok=True, verdict='accepted', file=path, prerequisite=parent['path'])
        require(all(verdict.get(k) == v for k, v in expected.items()), 'official verdict differs ' + path)
        if path in existing:
            require(existing[path].get('sha256') == digest(src) and existing[path].get('blob') == blob(src), 'conflicting archived candidate ' + path)
            continue
        record = {'path': path, 'kind': source['kind'], 'source': 'verification/oma-publication/' + path, 'sha256': digest(src), 'blob': blob(src),
                  'receipt': 'verification/oma-publication/receipts/' + stem + '.json', 'receipt_sha256': digest(raw),
                  'source_branch': source['source_branch'], 'source_commit': source['source_commit'], 'source_path': source['source_path'],
                  'prerequisite': parent['path'], 'prerequisite_blob': parent['git_blob'], 'checked_against': head, 'formal_commit': results['formal'],
                  'intake_preflight_commit': preflight['upstream_commit'], 'checker_run': 'https://github.com/tharunekam/math-work/actions/runs/' + str(args.run)}
        pending[record['source']] = src
        pending[record['receipt']] = raw
        plan['files'].append(record)
    if not pending:
        print('All requested files already present in the publisher manifest.')
        return
    pending['verification/oma-publication/ready.json'] = (json.dumps(plan, indent=2, ensure_ascii=False) + '\n').encode()
    require(not args.output.exists(), 'select a new output directory')
    for path, data in pending.items():
        target = args.output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    print('\n'.join(pending))


if __name__ == '__main__':
    main()
