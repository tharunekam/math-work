"""Read-only occupancy check for two additions against the upstream batch queue."""
import hashlib
import importlib.util
import json
import os
import re
import sys
import time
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


def phase(report, label):
    report['phase'] = label
    persist(report)
    print(label, flush=True)


def transient_read(report, read, *args, **kwargs):
    for delay in (5, 15, 30, None):
        try:
            return read(*args, **kwargs)
        except Exception as exc:
            match = re.search(r' returned HTTP (502|503|504)$', str(exc))
            if not match or delay is None:
                raise
            event = {'phase': report['phase'], 'http_status': int(match[1]), 'delay_s': delay, 'at': utc()}
            report['transient_retries'].append(event)
            persist(report)
            print(f"Transient HTTP {match[1]} on read. Retrying in {delay}s.", flush=True)
            time.sleep(delay)


def main_head(api, report, moment):
    phase(report, f'main_{moment}_ref')
    # Public Git advertisement requests one ref, downloads no pack and needs no token.
    env = {k: v for k, v in os.environ.items() if k not in ('GH_TOKEN', 'GITHUB_TOKEN')}
    env['GIT_TERMINAL_PROMPT'] = '0'
    ref = 'refs/heads/main'
    result = transient_read(report, api.run, 'git', 'ls-remote', '--exit-code', '--refs',
                            'https://github.com/lefttosolve2/open-math-agents.git', ref, env=env, timeout=45)
    fields = result.stdout.decode('ascii').split()
    if len(fields) != 2 or fields[1] != ref or not OID.fullmatch(fields[0]):
        raise ValueError('Invalid canonical main advertisement')
    sha = fields[0]
    report[f'main_{moment}_advertised'] = {'oid': sha, 'at': utc()}
    phase(report, f'main_{moment}_objects')
    known, paths = head_objects(api, [sha])[sha]
    if not known:
        raise ValueError('Cannot verify canonical main or its proofs directory')
    return {'oid': sha, 'path_blobs': paths, 'checked_at': utc()}


def covers(api, pr, row):
    if not row:
        return False
    if row['head_readable'] and not row['exact_head_blobs']:
        return row['identity'][1] == pr['headRefOid']
    return row['identity'] == api.batch_identity(pr)


def inventory(api):
    batches = api.open_competing_batches()  # Pinned PR #28 partition logic checks counts, pages, identities and title prefix.
    for number, pr in batches.items():
        if type(number) is not int or number <= 0 or number != pr['number']:
            raise ValueError('Invalid PR number in complete batch inventory')
        api.batch_identity(pr)
    return batches


def audit(api, report):
    report['main_at_start'] = main_head(api, report, 'start')
    phase(report, 'opening_inventory')
    batches = inventory(api)
    scanned = {}
    trees = {}
    for attempt in range(3):
        new = [pr for n, pr in batches.items() if not covers(api, pr, scanned.get(n))]
        unique = sorted({pr['headRefOid'] for pr in new} - trees.keys())
        print(f'Pass {attempt + 1}: {len(batches)} open batches, {len(unique)} new or moved head revisions.', flush=True)
        for offset in range(0, len(unique), 25):
            phase(report, f'pass_{attempt + 1}_objects_{offset + 1}_of_{len(unique)}')
            trees.update(head_objects(api, unique[offset:offset + 25]))
        for pr in new:
            known, present = trees[pr['headRefOid']]
            # A file present in a branch can be inherited. An inaccessible commit can still have a readable PR diff.
            changed = []
            if present or not known:
                phase(report, f"pass_{attempt + 1}_changed_files_pr_{pr['number']}")
                changed = sorted(set(PATHS) & api.rest_batch_files(pr))
            scanned[pr['number']] = {'identity': api.batch_identity(pr), 'head_readable': known,
                                     'exact_head_blobs': present, 'changed_targets': changed,
                                     'confirmed_with_pr_files': bool(present or not known)}
        phase(report, f'pass_{attempt + 1}_closing_inventory')
        fresh = inventory(api)
        same = set(fresh) == set(batches) and all(covers(api, pr, scanned[n]) for n, pr in fresh.items())
        report['passes'].append({'completed_at': utc(), 'initial_batches': len(batches), 'final_batches': len(fresh),
                                 'heads_queried': len(unique), 'stable': same})
        persist(report)
        if same:
            report['batch_heads'] = {str(n): {**scanned[n], 'final_identity': api.batch_identity(fresh[n])} for n in sorted(fresh)}
            report['main_at_end'] = main_head(api, report, 'end')
            report['matches'] = {p: sorted(n for n in fresh if p in scanned[n]['changed_targets']) for p in PATHS}
            report['outcome'] = 'occupied' if any(report['matches'].values()) or report['main_at_end']['path_blobs'] else 'clear'
            return
        batches = fresh
    raise ValueError('No stable final batch inventory after three passes')


def main():
    report = {'outcome': 'inconclusive', 'started_at': utc(), 'paths': PATHS, 'inventory_reader_commit': PIN,
              'actions_commit': os.environ.get('GITHUB_SHA'), 'actions_run': os.environ.get('GITHUB_RUN_ID'), 'passes': [], 'transient_retries': [], 'phase': 'load_reader',
              'scope': 'Open base-main PRs with the official [batch] title prefix, all authors. Tests for competing proof additions or modifications, and presence on current canonical main.'}
    persist(report)
    try:
        api = load_reader(Path(sys.argv[1]))
        gh_read = api.gh_json
        api.gh_json = lambda *args: transient_read(report, gh_read, *args)
        audit(api, report)
    except Exception as exc:
        # The pinned gh wrapper reduces HTTP failures to status codes and never prints authentication details.
        report['failure'] = f'{type(exc).__name__}: {exc}'
    report['ended_at'] = utc()
    persist(report)
    print(json.dumps({k: report[k] for k in ['outcome', 'failure', 'matches'] if k in report}), flush=True)
    return 0 if report['outcome'] != 'inconclusive' else 1


if __name__ == '__main__':
    sys.exit(main())
