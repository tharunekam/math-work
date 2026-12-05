"""Stage the XZ proof for the unchanged warm runner and retain early source-specific measurements."""
from hashlib import sha256
import json
import lzma
from pathlib import Path
import shutil
import sys
import time

HERE = Path(__file__).resolve().parent
STAGED = HERE.parent.parent / 'direct-official-stage'
RESULTS = Path('results')


def materialize():
    req = json.loads((HERE / 'official-request.json').read_bytes())
    name = Path(req['submission']).name
    assert req['submission_xz'] == name + '.xz'
    archive = (HERE / req['submission_xz']).read_bytes()
    if len(archive) != req['submission_xz_bytes'] or sha256(archive).hexdigest() != req['submission_xz_sha256']:
        raise ValueError('Compressed submission digest or length mismatch')
    source = lzma.decompress(archive, format=lzma.FORMAT_XZ)
    if len(source) != req['submission_bytes'] or sha256(source).hexdigest() != req['submission_sha256']:
        raise ValueError('Expanded submission digest or length mismatch')
    STAGED.mkdir(exist_ok=True)
    (STAGED / name).write_bytes(source)
    shutil.copyfile(HERE / 'official-request.json', STAGED / 'official-request.json')
    shutil.copyfile(HERE.parent / 'warm_check.py', STAGED / 'warm_check.py')
    RESULTS.mkdir(exist_ok=True)
    receipt = {k: req[k] for k in ('submission', 'submission_sha256', 'submission_bytes',
                                    'submission_xz', 'submission_xz_sha256', 'submission_xz_bytes')}
    receipt['shared_driver_sha256'] = sha256((STAGED / 'warm_check.py').read_bytes()).hexdigest()
    (RESULTS / 'expanded-source.json').write_text(json.dumps(receipt, indent=2) + '\n')


def snapshot(minimum_elapsed):
    resource = RESULTS / 'official-resources.jsonl'
    receipt = RESULTS / ('submission-' + str(minimum_elapsed) + 's.json')
    until = time.monotonic() + 180
    chosen = None
    last_seen = None
    while True:
        if resource.exists():
            for line in resource.read_bytes().splitlines(keepends=True):
                if not line.endswith(b'\n'):
                    continue
                record = json.loads(line)
                last_seen = record
                for proc in record['processes']:
                    if proc['exe'] != 'lean':
                        continue
                    if proc['elapsed_seconds'] < minimum_elapsed:
                        continue
                    if any(a.startswith('OMASubmission_') and a.endswith('.lean') for a in proc['arguments']):
                        chosen = record
                        break
                if chosen:
                    break
        if chosen or (RESULTS / 'official.json').exists() or time.monotonic() >= until:
            break
        time.sleep(1)
    req = json.loads((HERE / 'official-request.json').read_bytes())
    snapshot = {'upstream_base': req['upstream_base'], 'candidate_sha256': req['submission_sha256'],
                'requested_minimum_elapsed_seconds': minimum_elapsed, 'official_submission_sample': chosen,
                'last_observed_sample': last_seen, 'official_checker_already_exited': (RESULTS / 'official.json').exists()}
    receipt.write_text(json.dumps(snapshot, indent=2) + '\n')
    print(receipt.read_text(), end='', flush=True)


if __name__ == '__main__':
    if sys.argv[1:] == ['materialize']:
        materialize()
    elif len(sys.argv) == 3 and sys.argv[1] == 'snapshot':
        snapshot(int(sys.argv[2]))
    else:
        raise SystemExit('Use materialize or snapshot SECONDS')
