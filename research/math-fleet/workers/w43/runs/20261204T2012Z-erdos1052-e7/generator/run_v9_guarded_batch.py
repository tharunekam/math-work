"""Resume the authorized 100k-node High diagnostic with resource guards.

The frozen generator is not modified. A low-disk signal asks it to seal its
current journal and atomically retain all pending frames. No remote operation
or Lean build is performed by this supervisor.
"""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import signal
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parent
DRIVER = BASE / 'durable_sharp_v9_residue.py'
OUTPUT = BASE / 'runs_v9/high_1155_100k'
EXPECTED = 'e95315e3f08cd3d5a9ccb9a284892d5e2b601b48edb4d35b684004fec7d9012f'
FLOOR = 100 * 1024 * 1024
CAP = 100 * 1024 * 1024
TARGET = 100000


def free():
    v = os.statvfs(BASE)
    return v.f_bavail * v.f_frsize


def size():
    return sum(p.stat().st_size for p in OUTPUT.rglob('*') if p.is_file())


def main():
    assert hashlib.sha256(DRIVER.read_bytes()).hexdigest() == EXPECTED
    checkpoint = json.loads((OUTPUT / 'checkpoint.json').read_text())
    remaining = max(0, TARGET - checkpoint['entered_nodes'])
    if remaining == 0 or checkpoint['status'] == 'COMPLETE_UNVERIFIED':
        print(json.dumps({'status': 'AUTHORIZED_BATCH_TARGET_ALREADY_REACHED',
                          'entered_nodes': checkpoint['entered_nodes']}))
        return
    before_free, before_size = free(), size()
    if before_free < FLOOR or before_size >= CAP:
        print(json.dumps({'status': 'RESOURCE_GUARD_NO_RUN', 'free_bytes': before_free,
                          'data_bytes': before_size, 'entered_nodes': checkpoint['entered_nodes']}))
        return
    stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
    command = [sys.executable, str(DRIVER), '--mode', 'high', '--three-path-mod3',
               '--reserved-slot', '--reserved-none', '--mersenne-odd-tail', '--mersenne-window',
               '--residue-modulus', '1155', '--max-new-nodes', str(remaining),
               '--max-seconds', '50', '--output', str(OUTPUT)]
    log = OUTPUT / ('invocation-' + stamp + '.log')
    started = time.monotonic()
    stopped = None
    with log.open('w') as stream:
        process = subprocess.Popen(command, stdout=stream, stderr=subprocess.STDOUT)
        while process.poll() is None:
            if stopped is None and (free() < FLOOR or size() >= CAP):
                stopped = 'disk/data guard requested graceful checkpoint'
                process.send_signal(signal.SIGTERM)
            time.sleep(0.5)
        returncode = process.wait()
    progress = json.loads((OUTPUT / 'progress.json').read_text())
    receipt = {'utc': stamp, 'command': command, 'driver_sha256': EXPECTED,
               'seconds': time.monotonic() - started, 'exit_code': returncode,
               'supervisor_stop': stopped, 'free_bytes_before': before_free,
               'free_bytes_after': free(), 'data_bytes_before': before_size,
               'data_bytes_after': size(), 'log': str(log.relative_to(BASE)),
               'log_sha256': hashlib.sha256(log.read_bytes()).hexdigest(),
               'progress': progress}
    with (BASE / 'v9_guarded_batches.receipts.jsonl').open('a') as stream:
        stream.write(json.dumps(receipt, separators=(',', ':')) + '\n')
        stream.flush()
        os.fsync(stream.fileno())
    print(json.dumps(receipt, indent=2))
    if returncode:
        raise SystemExit(returncode)


if __name__ == '__main__':
    main()
