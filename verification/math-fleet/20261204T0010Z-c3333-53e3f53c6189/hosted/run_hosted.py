"""Reproduce and archive an existing finite CNF certificate; no proof submission.

The original source/checker remain unmodified. The small DRAT trace is derived
from positive-RUP additions and must pass unmodified drat-trim a second time.
No Lean or full-target acceptance follows from this computational checkpoint.
"""
from pathlib import Path
import datetime as dt
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE.parent
WORK = Path(os.environ['GITHUB_WORKSPACE']) / 'repro'
REPLAY = WORK / 'c3333-replay'
RESULTS = WORK / 'results'
CHECKER = WORK / 'drat-trim'
PIN = '2e3b2dc0ecf938addbd779d42877b6ed69d9a985'
CNF_HASH = '83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a'
DEADLINE = time.monotonic() + 27 * 60
for folder in (REPLAY, RESULTS, CHECKER):
    folder.mkdir(parents=True, exist_ok=True)

def stamp():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

receipt = {
    'schema_version': 1, 'started_at': stamp(),
    'kind': 'hosted_external_cnf_certificate_archive',
    'evidence_commit': os.environ.get('GITHUB_SHA'),
    'run_id': os.environ.get('GITHUB_RUN_ID'),
    'source_commit': 'd29d7f9d190fbd19a99c676c38194ee0cb184cfe',
    'checker_repository': 'https://github.com/marijnheule/drat-trim',
    'checker_revision': PIN, 'checker_source_modified': False,
    'python': sys.version, 'commands': [],
    'absolute_work_limit_seconds': 27 * 60,
    'cnf_sha256_expected': CNF_HASH,
    'verified': False, 'official_checked': False,
    'kernel_checked': False, 'full_root_solved': False,
    'scope': 'Strengthened C3333X3 CNF only; semantic bridges and the other 39 budget orbits remain unproved.',
}

def save():
    (RESULTS / 'hosted-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')

def run(name, command, *, cwd=None, timeout=120, stdout_path=None, expected=0):
    row = {'name': name, 'command': [str(x) for x in command], 'started_at': stamp(), 'timeout_seconds': timeout}
    receipt['commands'].append(row)
    out = stdout_path or RESULTS / (name + '.stdout.log')
    err = RESULTS / (name + '.stderr.log')
    started = time.monotonic()
    stop = None
    with out.open('wb') as stdout, err.open('wb') as stderr:
        child = subprocess.Popen(row['command'], cwd=cwd, stdout=stdout, stderr=stderr, start_new_session=True)
        while child.poll() is None:
            elapsed = time.monotonic() - started
            if time.monotonic() > DEADLINE:
                stop = 'absolute_work_deadline'
            elif elapsed > timeout:
                stop = 'wall_time_limit'
            elif shutil.disk_usage(WORK).free < 2 * 1024**3:
                stop = 'two_gib_disk_reserve'
            if stop:
                os.killpg(child.pid, signal.SIGTERM)
                try:
                    child.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(child.pid, signal.SIGKILL)
                    child.wait()
                break
            time.sleep(1)
        code = child.wait()
    row.update(exit_code=code, stopped_for=stop, elapsed_seconds=time.monotonic()-started,
               stdout=out.name, stderr=err.name, finished_at=stamp())
    save()
    print(json.dumps(row), flush=True)
    if stop or (expected is not None and code != expected):
        raise RuntimeError(f'{name} failed with exit {code}, stop={stop}')
    return code, out

try:
    if shutil.disk_usage(WORK).free < 8 * 1024**3:
        raise RuntimeError('At least 8 GiB free required before proof replay')
    for name, expected in [
        ('rebuild_exact_cnf.py', '413cd218758726c4c7f01db1335628e25e4f576d386d97af823d0cbbb27099b6'),
        ('replay_with_proof.py', 'b74818b364f7f9095e3b38d9a6c4bbaaf509551a5aba262602f5298b795145b1'),
    ]:
        source = EVIDENCE / 'c3333/replay' / name
        if expected:
            assert digest(source) == expected
        shutil.copyfile(source, REPLAY / name)
    native = next((WORK / 'review-deps').glob('pysolvers*.so'))
    receipt['pysolvers_sha256'] = digest(native)
    assert receipt['pysolvers_sha256'] == 'a74dd4a5b1b3959f181514130a12282324841f3a1e934092d4ac3437cc68cd91'
    run('reconstruct', [sys.executable, REPLAY / 'rebuild_exact_cnf.py'], timeout=180)
    cnf = REPLAY / 'complete-c3333.cnf'
    assert digest(cnf) == CNF_HASH
    run('replay', [sys.executable, REPLAY / 'replay_with_proof.py', '--seconds', '900'], timeout=960)
    solver = json.loads((REPLAY / 'replay-result.json').read_text())
    assert solver['status'] == 'UNSAT_REPORTED_WITH_TRACE'
    run('checker-init', ['git', 'init', CHECKER])
    run('checker-fetch', ['git', '-C', CHECKER, 'fetch', '--no-tags', '--depth=1', 'https://github.com/marijnheule/drat-trim.git', PIN])
    run('checker-checkout', ['git', '-C', CHECKER, 'checkout', '--detach', 'FETCH_HEAD'])
    assert subprocess.check_output(['git', '-C', CHECKER, 'rev-parse', 'HEAD'], text=True).strip() == PIN
    assert digest(CHECKER / 'drat-trim.c') == 'd834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee'
    tool = CHECKER / 'drat-trim'
    run('checker-build', ['gcc', CHECKER / 'drat-trim.c', '-D_DEFAULT_SOURCE', '-std=c99', '-O2', '-o', tool])
    receipt['checker_binary_sha256'] = digest(tool)
    sat = RESULTS / 'negative-control.cnf'
    empty = RESULTS / 'negative-control.drat'
    sat.write_text('p cnf 1 1\n1 0\n')
    empty.write_bytes(b'')
    code, log = run('negative-control', [tool, sat, empty, '-t', '10'], expected=None)
    assert code != 0 and '\ns VERIFIED\n' not in log.read_text()
    clrat = WORK / 'core.clrat'
    core = RESULTS / 'input-core.cnf'
    _, log = run('verify-raw', [tool, cnf, REPLAY / 'complete-c3333.drat', '-i', '-t', '600', '-L', clrat, '-C', '-c', core], timeout=660)
    assert '\ns VERIFIED\n' in log.read_text()
    adapter_source = HERE / 'clrat_to_drat.c'
    assert digest(adapter_source) == '702bdf57f0018bb789e8e9d7967e01a0aa3a6e6cf39cd4eaa206a550fa17f824'
    adapter = WORK / 'clrat_to_drat'
    run('adapter-build', ['gcc', adapter_source, '-D_DEFAULT_SOURCE', '-std=c99', '-O2', '-Wall', '-Wextra', '-Werror', '-o', adapter])
    compact = RESULTS / 'addition-only.drat'
    run('convert', [adapter, clrat, '352737', RESULTS / 'addition-only-format-metrics.json'], stdout_path=compact)
    _, log = run('verify-compact', [tool, cnf, compact, '-i', '-U', '-t', '300'], timeout=360)
    assert '\ns VERIFIED\n' in log.read_text()
    shutil.copyfile(cnf, RESULTS / 'complete-c3333.cnf')
    for name in ['rebuild-result.json', 'restoration.json', 'positive-controls.json', 'replay-input.json', 'replay-result.json', 'rebuilt-input.json']:
        shutil.copyfile(REPLAY / name, RESULTS / name)
    receipt.update(verified=True, raw_drat_sha256=digest(REPLAY / 'complete-c3333.drat'),
                   compact_drat_sha256=digest(compact), compact_drat_bytes=compact.stat().st_size,
                   clrat_sha256=digest(clrat), cnf_sha256=digest(cnf))
except BaseException as exc:
    receipt['failure'] = f'{type(exc).__name__}: {exc}'
    raise
finally:
    receipt['finished_at'] = stamp()
    save()
    manifest = {'files': [{'path':p.name, 'bytes':p.stat().st_size, 'sha256':digest(p)}
                          for p in sorted(RESULTS.iterdir()) if p.is_file() and p.name != 'MANIFEST.json']}
    (RESULTS / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
