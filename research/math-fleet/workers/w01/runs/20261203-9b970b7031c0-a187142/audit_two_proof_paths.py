"""Read-only occupancy check for two additions against the upstream batch queue."""
import hashlib
import importlib.util
import json
import os
import re
import sys
from pathlib import Path
from datetime import datetime, timezone

PATHS = ('proofs/oeis-a187142.R1.H1.lean', 'proofs/oeis-a162657.R1.H1.R1.H2.lean')
PIN = '353f0ad71e3594f3a9806bb2c31fe49398880d32'
CODE_HASH = 'afdfa861132b9cd54315240ec8d650e112bf764cc0983f0c337cbb23c2006be4'
REPO = 'repository(owner:"lefttosolve2",name:"open-math-agents")'
OID = re.compile(r'[0-9a-f]{40}')
OUT = Path('results/two-proof-paths.json')


def utc():
    return datetime.now(timezone.utc).isoformat()


def persist(report):
    OUT.parent.mkdir(exist_ok=True)
    temp = OUT.with_suffix('.tmp')
    temp.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    temp.replace(OUT)


def load_reader(path):
    if hashlib.sha256(path.read_bytes()).hexdigest() != CODE_HASH:
        raise ValueError('Pinned read-only helper source digest differs')
    spec = importlib.util.spec_from_file_location('audited_upstream_reader', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def head_objects(api, shas):
    fields = []
    for i, sha in enumerate(shas):
        if not OID.fullmatch(sha):
            raise ValueError('Invalid Git object ID')
        fields.append(f'h{i}:object(oid:"{sha}"){{oid __typename}}')
        # Anchor the directory expression. A null root or directory cannot establish absence.
        for code, name in [('d', 'proofs'), ('a', PATHS[0]), ('b', PATHS[1])]:
            fields.append(f'{code}{i}:object(expression:"{sha}:{name}"){{oid __typename}}')
    data = api.publisher_graphql('query { ' + REPO + ' { ' + ' '.join(fields) + ' } }')['repository']
    rows = {}
    for i, sha in enumerate(shas):
        anchor, directory = data[f'h{i}'], data[f'd{i}']
        known = (anchor == {'oid': sha, '__typename': 'Commit'} and directory is not None
                 and directory['__typename'] == 'Tree' and bool(OID.fullmatch(directory['oid'])))
        entries = [data[f'{key}{i}'] for key in 'ab']  # Missing response keys raise even when the commit is unavailable.
        if any(entry is not None and not OID.fullmatch(entry['oid']) for entry in entries):
            raise ValueError('Invalid exact-path object response')
        rows[sha] = (known, {p: entry['oid'] for p, entry in zip(PATHS, entries) if entry is not None})
    return rows


def main_head(api):
    row = api.publisher_graphql('query { ' + REPO + ' { nameWithOwner ref(qualifiedName:"refs/heads/main"){target{oid}} } }')['repository']
    if row['nameWithOwner'].lower() != api.UPSTREAM:
        raise ValueError('Unexpected upstream repository')
    sha = row['ref']['target']['oid']
    known, paths = head_objects(api, [sha])[sha]
    if not known:
        raise ValueError('Cannot verify canonical main or its proofs directory')
    return {'oid': sha, 'path_blobs': paths, 'checked_at': utc()}


def inventory(api):
    batches = api.open_competing_batches()  # Pinned PR #28 partition logic checks counts, pages, identities and title prefix.
    for number, pr in batches.items():
        if type(number) is not int or number <= 0 or number != pr['number']:
            raise ValueError('Invalid PR number in complete batch inventory')
        api.batch_identity(pr)
    return batches


def audit(api, report):
    report['main_at_start'] = main_head(api)
    batches = inventory(api)
    scanned = {}
    for attempt in range(3):
        new = [pr for n, pr in batches.items() if scanned.get(n, {}).get('identity') != api.batch_identity(pr)]
        unique = sorted({pr['headRefOid'] for pr in new})
        print(f'Pass {attempt + 1}: {len(batches)} open batches, {len(unique)} new or moved head revisions.', flush=True)
        trees = {}
        for offset in range(0, len(unique), 25):
            trees.update(head_objects(api, unique[offset:offset + 25]))
        for pr in new:
            known, present = trees[pr['headRefOid']]
            # A file present in a branch can be inherited. An inaccessible commit can still have a readable PR diff.
            changed = sorted(set(PATHS) & api.rest_batch_files(pr)) if present or not known else []
            scanned[pr['number']] = {'identity': api.batch_identity(pr), 'head_readable': known,
                                     'exact_head_blobs': present, 'changed_targets': changed,
                                     'confirmed_with_pr_files': bool(present or not known)}
        fresh = inventory(api)
        same = (set(fresh) == set(batches) and all(api.batch_identity(pr) == scanned[n]['identity'] for n, pr in fresh.items()))
        report['passes'].append({'completed_at': utc(), 'initial_batches': len(batches), 'final_batches': len(fresh),
                                 'heads_queried': len(unique), 'stable': same})
        persist(report)
        if same:
            report['batch_heads'] = {str(n): scanned[n] for n in sorted(fresh)}
            report['main_at_end'] = main_head(api)
            report['matches'] = {p: sorted(n for n in fresh if p in scanned[n]['changed_targets']) for p in PATHS}
            report['outcome'] = 'occupied' if any(report['matches'].values()) or report['main_at_end']['path_blobs'] else 'clear'
            return
        batches = fresh
    raise ValueError('No stable final batch inventory after three passes')


def main():
    report = {'outcome': 'inconclusive', 'started_at': utc(), 'paths': PATHS, 'inventory_reader_commit': PIN,
              'actions_commit': os.environ.get('GITHUB_SHA'), 'actions_run': os.environ.get('GITHUB_RUN_ID'), 'passes': [],
              'scope': 'Open base-main PRs with the official [batch] title prefix, all authors. Tests for competing proof additions or modifications, and presence on current canonical main.'}
    persist(report)
    try:
        audit(load_reader(Path(sys.argv[1])), report)
    except Exception as exc:
        # The pinned gh wrapper reduces HTTP failures to status codes and never prints authentication details.
        report['failure'] = f'{type(exc).__name__}: {exc}'
    report['ended_at'] = utc()
    persist(report)
    print(json.dumps({k: report[k] for k in ['outcome', 'failure', 'matches'] if k in report}), flush=True)
    return 0 if report['outcome'] != 'inconclusive' else 1


if __name__ == '__main__':
    sys.exit(main())
