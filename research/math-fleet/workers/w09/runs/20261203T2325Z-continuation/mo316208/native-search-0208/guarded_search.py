"""Run one exact cap search while the pre-existing w09 lease remains live.

Read-only GitHub token. No coordinator edits, submissions, or self-renewals.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse, base64, hashlib, json, os, signal, subprocess, sys, time, shutil
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
EXPECTED = {
    'worker': 'w09', 'worker_generation': 17,
    'target': 'mo-316208', 'target_generation': 1,
    'run_id': 'w09-20261203T2325Z-continuation',
}
URL = ('https://api.github.com/repos/tharunekam/math-work/contents/'
       'research/math-fleet/CONTROL.json?ref=math-fleet-control')

def validate_lease(state, now):
    worker = state['workers'][EXPECTED['worker']]
    target = state['targets'][EXPECTED['target']]
    assert worker['generation'] == EXPECTED['worker_generation'], 'worker generation changed'
    assert target['generation'] == EXPECTED['target_generation'], 'target generation changed'
    for lease in (worker['lease'], target['lease']):
        assert lease and lease['run_id'] == EXPECTED['run_id'], 'run ownership changed'
        assert lease['worker_generation'] == EXPECTED['worker_generation'], 'lease fence changed'
        assert lease['target'] == EXPECTED['target'], 'target changed'
        expires = datetime.fromisoformat(lease['expires_at'].replace('Z', '+00:00'))
        assert now < expires, 'lease expired'
    assert target['lease']['worker'] == EXPECTED['worker'], 'target worker changed'
    assert target['lease']['target_generation'] == EXPECTED['target_generation'], 'target fence changed'
    return {'revision': state['revision'], 'expires_at': target['lease']['expires_at']}

def check_lease():
    headers = {'Accept': 'application/vnd.github+json', 'User-Agent': 'w09-exact-cap-search'}
    token = os.environ.get('GH_TOKEN')
    if token:
        headers['Authorization'] = 'Bearer ' + token
    with urlopen(Request(URL, headers=headers), timeout=20) as response:
        body = json.load(response)
    state = json.loads(base64.b64decode(body['content']))
    result = validate_lease(state, datetime.now(timezone.utc))
    print(json.dumps({'lease_check': 'pass', **result}), flush=True)
    return result

def check_sources():
    request = json.loads((HERE / 'SEARCH_QUEUE.json').read_text())
    assert request['expected_lease'] == EXPECTED
    for entry in request['sources']:
        source = (HERE / entry['path']).resolve()
        assert source.is_relative_to(HERE)
        data = source.read_bytes()
        assert hashlib.sha256(data).hexdigest() == entry['sha256'], entry['path']
    return request

def stop_group(process):
    if process and process.poll() is None:
        os.killpg(process.pid, signal.SIGTERM)
        try:
            process.wait(timeout=8)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait(timeout=5)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--task', required=True, choices=['pure90', 'pure94', 'longQ'])
    parser.add_argument('--check-only', action='store_true')
    args = parser.parse_args()
    request = check_sources()
    initial = check_lease()
    if args.check_only:
        return
    start = time.monotonic()
    results = HERE / 'results'
    results.mkdir(exist_ok=True)
    seconds = 2400 if args.task == 'longQ' else 1200
    if args.task == 'longQ':
        command = [sys.executable, '-u', 'caps/q7_long_search.py', '--packet',
                   'periodic/bulk-candidate-8-7.json', '--out', 'long-results',
                   '--seconds', '2400', '--per', '12', '--max-C', '95',
                   '--lowmax', '40', '--divisor-entries', '800000', '--seed', '7302',
                   '--centers', '74', '82', '90', '94', '--warm', 'warm.jsonl']
        import ortools
        solver = {'name': 'ortools', 'version': ortools.__version__}
    else:
        command = [sys.executable, 'caps/q7_transfer.py', args.task[4:], '--unrestricted',
                   '--seconds', '1200', '--seed', '2718', '--solver', 'cadical']
        binary = Path(shutil.which('cadical'))
        solver = {'name': 'cadical', 'version': subprocess.check_output([str(binary), '--version'], text=True).strip(),
                  'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest()}
    receipt = {'scope': 'bounded exact Q7 cap search; not a root proof',
               'expected_lease': EXPECTED, 'task': args.task, 'command': command, 'solver': solver,
               'initial_lease': initial, 'head_sha': os.environ.get('GITHUB_SHA'),
               'started_at': datetime.now(timezone.utc).isoformat(),
               'source_manifest_sha256': hashlib.sha256((HERE / 'SEARCH_QUEUE.json').read_bytes()).hexdigest()}
    process = None
    try:
        with (results / f'search-{args.task}.log').open('w') as log:
            process = subprocess.Popen(command, cwd=HERE, stdout=log, stderr=subprocess.STDOUT,
                                       start_new_session=True)
            while process.poll() is None:
                if time.monotonic() - start > seconds + 120:
                    raise RuntimeError('wall-clock budget exhausted')
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    receipt['latest_lease'] = check_lease()
            receipt['exit_code'] = process.returncode
            if process.returncode:
                raise RuntimeError('search process failed')
        check_lease()
        receipt['status'] = 'completed'
    except Exception as error:
        receipt['status'] = 'stopped'
        receipt['reason'] = type(error).__name__ + ': ' + str(error)
        stop_group(process)
        raise
    finally:
        stop_group(process)
        receipt['seconds'] = round(time.monotonic() - start, 3)
        receipt['finished_at'] = datetime.now(timezone.utc).isoformat()
        receipt['outputs'] = []
        output_paths = list((HERE / 'caps').glob('*.json*'))
        if (HERE / 'long-results').exists():
            output_paths += list((HERE / 'long-results').glob('*.json*'))
        for path in sorted(output_paths):
            data = path.read_bytes()
            (results / path.name).write_bytes(data)
            receipt['outputs'].append({'name': path.name, 'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)})
        (results / f'guard-receipt-{args.task}.json').write_text(json.dumps(receipt, indent=2) + '\n')
        print(json.dumps(receipt, indent=2), flush=True)
        for line in (results / f'search-{args.task}.log').read_text().splitlines()[-8:]:
            print(line, flush=True)

if __name__ == '__main__':
    main()
