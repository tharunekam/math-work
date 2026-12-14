"""Serialize Lean checks and preserve their exact bounded process receipts."""

from contextlib import contextmanager
from pathlib import Path
import datetime
import fcntl
import hashlib
import json
import os
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent
SDK = ROOT.parent / 'lean-runtime/elan/toolchains/leanprover--lean4---v4.33.1'
LOCK = ROOT / 'lean-process.lock'


@contextmanager
def lean_lock():
    with LOCK.open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(lock, fcntl.LOCK_UN)


def rss_kib(pid):
    try:
        for line in Path('/proc', str(pid), 'status').read_text().splitlines():
            if line.startswith('VmRSS:'):
                return int(line.split()[1])
    except FileNotFoundError:
        pass
    return 0


def run(command, cwd, prefix, *, extra_env=None, timeout=300, rss_mib=3500):
    cwd = Path(cwd).resolve()
    prefix = Path(prefix).resolve()
    prefix.parent.mkdir(parents=True, exist_ok=True)
    stdout_path = Path(str(prefix) + '.stdout.log')
    stderr_path = Path(str(prefix) + '.stderr.log')
    receipt_path = Path(str(prefix) + '.receipt.json')
    if not 0 < timeout <= 300 or not 0 < rss_mib <= 3500:
        raise ValueError('This runner permits at most 300 seconds and 3500 MiB RSS.')
    for path in [stdout_path, stderr_path, receipt_path]:
        if path.exists():
            raise FileExistsError(f'Choose a new receipt prefix; refusing to overwrite {path}')
    reservation_path = Path(str(prefix) + '.reservation.json')
    with reservation_path.open('x') as reservation:
        json.dump({'command': command, 'cwd': str(cwd), 'pid': os.getpid(),
                   'reserved_at': datetime.datetime.now(datetime.timezone.utc).isoformat()},
                  reservation, indent=2)
        reservation.write('\n')
    env = os.environ.copy()
    env['PATH'] = str(SDK / 'bin') + ':' + env['PATH']
    env['LEAN_PATH'] = str(ROOT)
    env['LEAN_NUM_THREADS'] = '1'
    env['TMPDIR'] = str(ROOT)
    if extra_env:
        env.update(extra_env)
    peak = 0
    stopped_by = None
    with lean_lock():
        stamp = datetime.datetime.now(datetime.timezone.utc).isoformat()
        start = time.monotonic()
        with stdout_path.open('xb') as out, stderr_path.open('xb') as err:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=out,
                                       stderr=err, start_new_session=True)
            while process.poll() is None:
                peak = max(peak, rss_kib(process.pid))
                if peak > rss_mib * 1024:
                    stopped_by = 'rss_ceiling'
                elif time.monotonic() - start > timeout:
                    stopped_by = 'timeout'
                if stopped_by:
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
                    break
                time.sleep(0.1)
        record = {
            'command': command,
            'cwd': str(cwd),
            'started_at': stamp,
            'elapsed_seconds': round(time.monotonic() - start, 3),
            'exit_code': process.returncode,
            'stopped_by': stopped_by,
            'max_sampled_rss_kib': peak,
            'timeout_seconds': timeout,
            'rss_limit_mib': rss_mib,
            'lean_path': env['LEAN_PATH'],
            'sdk': str(SDK),
            'stdout_path': str(stdout_path),
            'stderr_path': str(stderr_path),
            'stdout_bytes': stdout_path.stat().st_size,
            'stderr_bytes': stderr_path.stat().st_size,
            'stdout_sha256': hashlib.sha256(stdout_path.read_bytes()).hexdigest(),
            'stderr_sha256': hashlib.sha256(stderr_path.read_bytes()).hexdigest(),
        }
        with receipt_path.open('x') as receipt:
            json.dump(record, receipt, indent=2)
            receipt.write('\n')
        print(json.dumps(record), flush=True)
        for label, path in [('stdout', stdout_path), ('stderr', stderr_path)]:
            text = path.read_text(errors='replace')
            if text:
                print(label + ':\n' + text[-5000:], flush=True)
        return record
