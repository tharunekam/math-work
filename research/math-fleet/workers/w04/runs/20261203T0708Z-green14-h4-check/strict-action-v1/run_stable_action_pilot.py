#!/usr/bin/env python3
"""Profile a proven equal evaluator that forces all six Nat state fields before each recursive action."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import resource
import secrets
import subprocess
import sys
import time

ROOT = Path('/workspace/scratch/3a0c62df6bd8')
C = ROOT / 'fleet-w04/green14-check'
FC = ROOT / 'lean-runtime/formal-conjectures'
TARGET = 'Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4'
SOURCE = ROOT / 'fleet-w04/strict-action-786-candidate/H4StrictActionResidual117_84_786.lean'
EXPECTED = 'd1902784617f2200b8fe44053380aacaf2509df3980d921edfe1820137477655'
tag = sys.argv[1]
extra_args = sys.argv[2:]
assert extra_args in ([], ['-j1']), 'only documented scheduling diagnostic supported'
dest = C / tag
dest.mkdir(exist_ok=False)
digest = lambda b: hashlib.sha256(b).hexdigest()
utc = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
raw = SOURCE.read_bytes()
assert digest(raw) == EXPECTED
import re
markers = re.findall(r'^#print \"(OMA_AUDIT_[0-9a-f]+)\"$', raw.decode(), re.MULTILINE)
assert len(markers) == 1
nonce = markers[0]
assert digest(nonce.encode()) == '9f60e7f37124463cd5e74ff0320b0f71a56740ba0b1126513aea8dd13a11c140'
guard = 'helper-only residual117_84_786 : Closed residualState5'
stage = FC / SOURCE.name
stage.write_bytes(raw)
command = ['stdbuf', '-oL', '-eL', 'timeout', '1800', 'lake', 'env', 'lean', '--json', '--profile', *extra_args, stage.name]
receipt = {
    'kind': 'stable_action_786_node_residual_not_full_H4',
    'target_context': TARGET, 'pilot_source_sha256': EXPECTED, 'pilot_source_bytes': len(raw),
    'original_full_candidate_sha256': '8fd743d6b97aa4e1c9a85f3a17219b579a653c91c74b922bcc36afcb34d6ff15',
    'leaf': 'c117_84/residualState5', 'native_search_nodes': 786, 'remaining_fuel': 213, 'search_index': 53, 'state_definitions': 16, 'kernel_checked_literal_equality_required': True, 'strict_evaluator_equivalence_and_soundness_required': True, 'staged_action_pointwise_equality_required': True, 'small_kernel_guard_before_largest_leaf': True,
    'state_native_codegen_suppressed_by_explicit_modifiers': True, 'stdio_line_buffered_for_diagnostics': True, 'full_H4_proof_compiled': False,
    'guarded_source_sha256': digest(stage.read_bytes()), 'guarded_source_bytes': stage.stat().st_size,
    'root_guard': guard, 'audit_marker_sha256': digest(nonce.encode()),
    'command': command, 'working_directory': str(FC), 'started_at': utc(),
    'scheduling': 'default' if not extra_args else 'one_thread_cli_diagnostic',
    'kernel_trust_and_proof_source_unchanged': True,
    'checker_sha256': digest((C / 'tools/check.sh').read_bytes()),
    'script_sha256': digest(Path(__file__).read_bytes()),
    'native_candidate_deadline_seconds': 1800, 'status': 'running',
}
def save():
    (dest / 'run.json').write_text(json.dumps(receipt, indent=2) + '\n')
def event(value):
    with (dest / 'progress.jsonl').open('a') as f:
        f.write(json.dumps(value) + '\n')
    print(json.dumps(value), flush=True)
def processes(root_pid):
    rows = {}
    for p in Path('/proc').iterdir():
        if not p.name.isdigit(): continue
        try:
            fields = (p / 'stat').read_text().rsplit(')', 1)[1].split()
            rows[int(p.name)] = {
                'pid': int(p.name), 'ppid': int(fields[1]),
                'cpu_ticks': int(fields[11]) + int(fields[12]),
                'rss_kib': int(fields[21]) * os.sysconf('SC_PAGE_SIZE') // 1024,
                'threads': int(fields[17]), 'state': fields[0],
                'command': (p / 'comm').read_text().strip(),
            }
        except (OSError, ValueError, IndexError): pass
    owned = {root_pid}
    while True:
        new = owned | {p for p, r in rows.items() if r['ppid'] in owned}
        if new == owned: break
        owned = new
    selected = [r for p, r in rows.items() if p in owned]
    return {'processes': selected,
            'rss_sum_kib': sum(r['rss_kib'] for r in selected),
            'cpu_seconds': sum(r['cpu_ticks'] for r in selected) / os.sysconf('SC_CLK_TCK')}

save(); start = time.monotonic()
with (dest / 'stdout.jsonl').open('wb') as out, (dest / 'stderr.log').open('wb') as err:
    proc = subprocess.Popen(command, cwd=FC, stdout=out, stderr=err)
    event({'event': 'started', 'at': receipt['started_at'], 'tag': tag, 'scheduling': receipt['scheduling']})
    while True:
        try:
            rc = proc.wait(timeout=30)
            break
        except subprocess.TimeoutExpired:
            snap = {'event': 'progress', 'at': utc(), 'elapsed_seconds': round(time.monotonic()-start, 3),
                    **processes(proc.pid),
                    'stdout_bytes': (dest / 'stdout.jsonl').stat().st_size,
                    'stderr_bytes': (dest / 'stderr.log').stat().st_size}
            receipt['last_progress'] = snap
            save(); event(snap)
receipt.update(status='finished', finished_at=utc(), exit_code=rc,
               elapsed_seconds=round(time.monotonic()-start, 3),
               source_unchanged=digest(SOURCE.read_bytes()) == EXPECTED,
               guarded_source_unchanged=digest(stage.read_bytes()) == receipt['guarded_source_sha256'],
               waited_children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
               official_verdict=None)
event({'event': 'finished', 'at': receipt['finished_at'], 'exit_code': rc,
       'elapsed_seconds': receipt['elapsed_seconds'], 'scope': receipt['kind']})
receipt['outputs'] = {n: {'bytes': (dest/n).stat().st_size, 'sha256': digest((dest/n).read_bytes())}
                      for n in ['stdout.jsonl', 'stderr.log', 'progress.jsonl']}
save()
sys.exit(rc)
