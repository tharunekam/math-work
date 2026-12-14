import datetime
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

label, *argv = sys.argv[1:]
root = Path(__file__).resolve().parent
stdout = root / (label + '.stdout')
stderr = root / (label + '.stderr')
start = time.monotonic()
started_at = datetime.datetime.now(datetime.timezone.utc).isoformat()
timed_out = False
with stdout.open('wb') as out, stderr.open('wb') as err:
    proc = subprocess.Popen(argv, stdout=out, stderr=err, start_new_session=True)
    while True:
        waited, status, usage = os.wait4(proc.pid, os.WNOHANG)
        if waited:
            proc.returncode = os.waitstatus_to_exitcode(status)
            break
        if time.monotonic() - start > 300:
            timed_out = True
            os.killpg(proc.pid, signal.SIGKILL)
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            break
        time.sleep(0.05)
record = {
    'argv': argv,
    'cwd': os.getcwd(),
    'started_at': started_at,
    'elapsed_seconds': time.monotonic() - start,
    'exit_code': proc.returncode,
    'timeout_seconds': 300,
    'timed_out': timed_out,
    'peak_rss_kib': usage.ru_maxrss,
    'observed_rss_at_most_3500_mib': usage.ru_maxrss <= 3500 * 1024,
    'rss_policy': 'per-child wait4 measurement; no address-space or sampled-RSS limit',
    'LEAN_NUM_THREADS': os.environ.get('LEAN_NUM_THREADS'),
    'LEAN_PATH': os.environ.get('LEAN_PATH'),
    'stdout_sha256': hashlib.sha256(stdout.read_bytes()).hexdigest(),
    'stderr_sha256': hashlib.sha256(stderr.read_bytes()).hexdigest(),
    'stdout_bytes': stdout.stat().st_size,
    'stderr_bytes': stderr.stat().st_size,
}
(root / (label + '.json')).write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record, indent=2))
sys.exit(0 if proc.returncode == 0 and not timed_out and record['observed_rss_at_most_3500_mib'] else 1)
