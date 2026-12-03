#!/usr/bin/env python3
"""Run an explicitly partial A242 kernel diagnostic; never issue an official verdict."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/3a0c62df6bd8')
FC = ROOT / 'lean-runtime/formal-conjectures'
source, expected, destination = Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3])
assert source.is_relative_to(ROOT) and destination.is_relative_to(ROOT)
destination.mkdir(exist_ok=False)
sha = lambda b: hashlib.sha256(b).hexdigest()
utc = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
raw = source.read_bytes()
assert sha(raw) == expected
stage = FC / source.name
assert not stage.exists(), 'diagnostic filename already exists'
stage.write_bytes(raw)
command = ['stdbuf', '-oL', '-eL', 'timeout', '1800', 'lake', 'env', 'lean', '--json', '--profile', stage.name]
receipt = {
    'schema_version': 1, 'kind': 'partial_A242_computational_certificate_diagnostic',
    'full_H1_checked': False, 'official_verdict': None,
    'source': str(source), 'source_sha256': expected, 'source_bytes': len(raw),
    'staged_source': str(stage), 'source_sha256_before': sha(stage.read_bytes()),
    'command': command, 'working_directory': str(FC), 'started_at': utc(),
    'script_sha256': sha(Path(__file__).read_bytes()), 'status': 'running',
    'scheduling': 'default; proof-valued defs serialize candidate certificate elaboration',
    'instrumentation': 'CLI profiler and external process samples; no proof-trust changes',
}
def save():
    (destination / 'run.json').write_text(json.dumps(receipt, indent=2) + '\n')
def event(value):
    with (destination / 'progress.jsonl').open('a') as f:
        f.write(json.dumps(value) + '\n')
    print(json.dumps(value), flush=True)
def processes(root_pid):
    rows = {}
    for p in Path('/proc').iterdir():
        if not p.name.isdigit():
            continue
        try:
            f = (p / 'stat').read_text().rsplit(')', 1)[1].split()
            rows[int(p.name)] = {
                'pid': int(p.name), 'ppid': int(f[1]), 'cpu_ticks': int(f[11]) + int(f[12]),
                'rss_kib': int(f[21]) * os.sysconf('SC_PAGE_SIZE') // 1024,
                'threads': int(f[17]), 'state': f[0], 'command': (p / 'comm').read_text().strip(),
            }
        except (OSError, ValueError, IndexError):
            pass
    owned = {root_pid}
    while True:
        new = owned | {p for p, r in rows.items() if r['ppid'] in owned}
        if new == owned:
            break
        owned = new
    selected = [r for p, r in rows.items() if p in owned]
    return {'processes': selected, 'rss_sum_kib': sum(r['rss_kib'] for r in selected),
            'cpu_seconds': sum(r['cpu_ticks'] for r in selected) / os.sysconf('SC_CLK_TCK')}
save()
start = time.monotonic()
with (destination / 'stdout.jsonl').open('wb') as out, (destination / 'stderr.log').open('wb') as err:
    proc = subprocess.Popen(command, cwd=FC, stdout=out, stderr=err)
    event({'event': 'started', 'at': receipt['started_at'], 'source_sha256': expected})
    while True:
        try:
            rc = proc.wait(timeout=30)
            break
        except subprocess.TimeoutExpired:
            snap = {'event': 'progress', 'at': utc(), 'elapsed_seconds': round(time.monotonic()-start, 3),
                    **processes(proc.pid),
                    'stdout_bytes': (destination / 'stdout.jsonl').stat().st_size,
                    'stderr_bytes': (destination / 'stderr.log').stat().st_size}
            receipt['last_progress'] = snap
            save()
            event(snap)
receipt.update(status='finished', finished_at=utc(), exit_code=rc,
               elapsed_seconds=round(time.monotonic()-start, 3),
               source_sha256_after=sha(source.read_bytes()), staged_sha256_after=sha(stage.read_bytes()),
               source_unchanged=sha(source.read_bytes()) == expected and sha(stage.read_bytes()) == expected,
               waited_children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
event({'event': 'finished', 'at': receipt['finished_at'], 'exit_code': rc,
       'elapsed_seconds': receipt['elapsed_seconds'], 'full_H1_checked': False})
receipt['outputs'] = {n: {'bytes': (destination/n).stat().st_size, 'sha256': sha((destination/n).read_bytes())}
                      for n in ['stdout.jsonl', 'stderr.log', 'progress.jsonl']}
save()
sys.exit(rc)
