"""Read-only occupancy check for two additions against the upstream batch queue."""
import hashlib
import importlib.util
import json
import os
import re
import sys
import tempfile
import time
from pathlib import Path
from datetime import datetime, timezone

PATHS = ('proofs/oeis-a187142.R1.H1.lean', 'proofs/oeis-a162657.R1.H1.R1.H2.lean')
PIN = '353f0ad71e3594f3a9806bb2c31fe49398880d32'
CODE_HASH = 'afdfa861132b9cd54315240ec8d650e112bf764cc0983f0c337cbb23c2006be4'
AUXILIARY = 'proofs/oeis-a354457.lean'
SCOPED = (*PATHS, AUXILIARY)
PREREQUISITES = {
    'reductions/oeis-a187142.R1.lean': '73e9bccd0ffaddc0ebbf26d0bf2025a11c71e5a8',
    'statements/oeis-a187142.lean': 'c3ecb515d1c7704ff576a060b2c2b500b19339eb',
    'reductions/oeis-a162657.R1.H1.R1.lean': 'df27d8c6f8b1bfaed401c298b59277553b823992',
    'reductions/oeis-a162657.R1.lean': 'eccb82066437feaeb77c4decc02405672a5d4ed1',
    'statements/oeis-a162657.lean': '82e65c6df84f931f3e84a02d150937fa35449d53',
}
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


def inspect_main(api, report):
    phase(report, 'canonical_main_git_fetch')
    env = {k: v for k, v in os.environ.items() if k not in ('GH_TOKEN', 'GITHUB_TOKEN')}
    env.update(GIT_TERMINAL_PROMPT='0', GIT_NO_LAZY_FETCH='1')
    with tempfile.TemporaryDirectory() as repo:
        api.run('git', 'init', '--bare', '--quiet', repo, env=env)
        transient_read(report, api.run, 'git', '-C', repo, '-c', 'protocol.version=2', 'fetch', '--depth=1',
                       '--no-tags', '--filter=blob:none', 'https://github.com/lefttosolve2/open-math-agents.git',
                       '+refs/heads/main:refs/heads/audited-main', env=env, timeout=120)
        sha = api.run('git', '-C', repo, 'rev-parse', 'refs/heads/audited-main', env=env).stdout.decode().strip()
        if not OID.fullmatch(sha):
            raise ValueError('Invalid canonical main SHA')
        report['main_sha'] = sha
        report['main_fetched_at'] = utc()
        phase(report, 'canonical_main_exact_paths')
        raw = api.run('git', '-C', repo, 'ls-tree', '-rz', sha, '--', *SCOPED, *PREREQUISITES, env=env).stdout
    entries = {}
    for entry in raw.split(b'\0'):
        if entry:
            info, path = entry.decode().split('\t', 1)
            _, kind, oid = info.split()
            if path in entries or path not in (*SCOPED, *PREREQUISITES) or kind != 'blob' or not OID.fullmatch(oid):
                raise ValueError('Unexpected canonical Git tree entry')
            entries[path] = oid
    report['main_prerequisites'] = {p: entries.get(p) for p in PREREQUISITES}
    report['main_paths'] = {p: entries.get(p) for p in SCOPED}
    if report['main_prerequisites'] != PREREQUISITES:
        raise ValueError('Canonical prerequisite blobs differ from accepted proof evidence')


def snapshot_cache(state, report):
    cache = state.get('competing_batch_files', {})
    # The pinned helper inserts each row only after complete changed-file count/page/identity checks.
    report['cached_rows'] = {n: {'identity': row['identity'], 'target_paths': sorted(set(row['paths']).intersection(SCOPED))}
                             for n, row in cache.items()}
    report['completed_rows'] = len(cache)
    persist(report)


def audit(api, report, state):
    original_read = api.gh_json
    original_inventory = api.open_competing_batches
    roster = {}
    calls = 0

    def observe_inventory():
        result = original_inventory()
        roster.clear()
        roster.update({pr['id']: n for n, pr in result.items()})
        return result

    def read(*args):
        nonlocal calls
        calls += 1
        report['read_calls'] = calls
        if args[0] == 'graphql':
            query = next(a for a in args if isinstance(a, str) and a.startswith('query='))
            ids = [json.loads(raw) for raw in re.findall(r'node\(id:("[^"\\]+")\)', query)]
            ids.extend(a[3:] for a in args if isinstance(a, str) and a.startswith('id='))
            report['last_read'] = {'kind': 'batch_changed_files' if 'files(first:' in query else 'batch_revision' if ids else 'batch_census',
                                   'prs': [roster.get(id_) for id_ in ids]}
        else:
            if 'GET' not in args or not any('/files' in str(a) for a in args):
                raise ValueError('Unexpected API request outside read-only PR files')
            report['last_read'] = {'kind': 'paginated_pr_files', 'endpoint': next(a for a in args if '/files' in str(a))}
        if calls % 10 == 0:
            snapshot_cache(state, report)
            print(f"Read {calls}. Completed {report['completed_rows']} batch file lists.", flush=True)
        return transient_read(report, original_read, *args)

    api.gh_json = read
    api.open_competing_batches = observe_inventory
    for attempt in range(1, 4):
        phase(report, f'pass_{attempt}_upstream_changed_files')
        # Use the merged reader without any change to its search, pagination, file or identity checks.
        api.collect_competing_batch_paths(state)
        snapshot_cache(state, report)
        phase(report, f'pass_{attempt}_fresh_end_census')
        fresh = api.open_competing_batches()
        cache = state['competing_batch_files']
        stale = [n for n, pr in fresh.items() if cache.get(str(n), {}).get('identity') != api.batch_identity(pr)]
        report['passes'].append({'at': utc(), 'end_census_size': len(fresh), 'new_or_changed_prs': sorted(stale)})
        if stale:
            continue
        report['end_census_at'] = utc()
        report['end_census_prs'] = sorted(fresh)
        report['matches'] = {p: sorted(n for n in fresh if p in cache[str(n)]['paths']) for p in SCOPED}
        return
    raise ValueError('A moving batch inventory still has unread or stale PR rows')


def main():
    report = {'schema': 'w01-target-changed-files-v1', 'outcome': 'inconclusive', 'started_at': utc(),
              'paths': PATHS, 'auxiliary_read_only_path': AUXILIARY, 'inventory_reader_commit': PIN,
              'actions_commit': os.environ.get('GITHUB_SHA'), 'actions_run': os.environ.get('GITHUB_RUN_ID'),
              'passes': [], 'transient_retries': [], 'phase': 'load_reader', 'completed_rows': 0,
              'scope': 'All authors of open base-main PRs with official batch-title prefix. Changed paths include previous names on renames. The A354457 result is a read-only lookup for w08.'}
    state = {}
    persist(report)
    try:
        api = load_reader(Path(sys.argv[1]))
        audit(api, report, state)
        inspect_main(api, report)
        report['by_path'] = {p: 'occupied' if report['main_paths'][p] or report['matches'][p] else 'clear' for p in SCOPED}
        report['outcome'] = 'occupied' if any(report['by_path'][p] == 'occupied' for p in PATHS) else 'clear'
        report['phase'] = 'complete'
    except Exception as exc:
        report['failure'] = f'{type(exc).__name__}: {exc}'
    snapshot_cache(state, report)
    report['ended_at'] = utc()
    persist(report)
    print(json.dumps({k: report[k] for k in ['outcome', 'phase', 'failure', 'completed_rows', 'matches'] if k in report}), flush=True)
    return 0 if report['outcome'] != 'inconclusive' else 1


if __name__ == '__main__':
    sys.exit(main())
