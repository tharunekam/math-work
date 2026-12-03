#!/usr/bin/env python3
"""Run the unmodified official checker and bind its result to exact inputs."""
from pathlib import Path
import datetime
import hashlib
import json
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
RUNTIME = ROOT / 'active-work/runtime'
PACKET = ROOT / 'active-work/a265733'
SOURCE = PACKET / 'proofs/oeis-a265733.R1.H1.lean'
CHECKER_SOURCE = RUNTIME / 'checker/proofs/oeis-a265733.R1.H1.lean'
EXPECTED = '9aac2ba772cb47a3283372f7db2d39926636d89ebd2c59e58c37a611beb3091b'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def git(*args):
    return subprocess.check_output(['git', '-C', str(RUNTIME / 'checker'), *args], text=True).strip()

assert digest(SOURCE) == EXPECTED
assert digest(CHECKER_SOURCE) == EXPECTED
run_id = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
out = PACKET / 'receipts' / run_id
out.mkdir(parents=True, exist_ok=False)
verdict = RUNTIME / ('verdict-a265733-h1-' + run_id + '.json')
assert not verdict.exists()
cmd = [str(RUNTIME / 'run'), 'check', 'proofs/oeis-a265733.R1.H1.lean', str(verdict)]
receipt = {
    'started_utc': stamp(), 'state': 'queued_or_running', 'command': cmd,
    'target': 'OMA.R_oeis_a265733_R1.H1', 'theorem': 'OMA.solution',
    'source_sha256': EXPECTED, 'source_bytes': SOURCE.stat().st_size,
    'source_git_blob': git('hash-object', str(CHECKER_SOURCE)),
    'checker_revision': git('rev-parse', 'HEAD'),
    'check_sh_sha256': digest(RUNTIME / 'checker/tools/check.sh'),
    'lint_py_sha256': digest(RUNTIME / 'checker/tools/lint.py'),
    'prerequisite_git_blob': git('rev-parse', 'HEAD:reductions/oeis-a265733.R1.lean'),
    'statement_git_blob': git('rev-parse', 'HEAD:statements/oeis-a265733.lean'),
    'formal_conjectures_revision': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib_revision': '0df444a360eaa60ab8c11dca51a86af692955474',
    'lean_version': '4.33.1',
    'canonical_runtime_lock': '/workspace/scratch/993f2fea07fd/lean-env/runtime.lock',
    'exclusive_lock_wait_seconds': 1800,
    'private_runner_sha256': digest(RUNTIME / 'run'),
    'pinned_lock_adapter_sha256': digest(RUNTIME / 'runtime_lock.sh'),
    'official_checker_modified': False,
}
receipt_path = out / 'checker-receipt.json'
receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'run_id': run_id, 'receipt': str(receipt_path), 'state': 'running'}), flush=True)
started = time.monotonic()
with (out / 'stdout.txt').open('wb') as stdout, (out / 'stderr.txt').open('wb') as stderr:
    result = subprocess.run(cmd, cwd=ROOT, stdout=stdout, stderr=stderr)
receipt.update(finished_utc=stamp(), wall_seconds=round(time.monotonic()-started, 3),
               exit_code=result.returncode, state='finished',
               source_sha256_after=digest(SOURCE),
               checker_source_sha256_after=digest(CHECKER_SOURCE),
               check_sh_sha256_after=digest(RUNTIME / 'checker/tools/check.sh'))
if verdict.exists():
    content = verdict.read_bytes()
    (out / 'verdict.json').write_bytes(content)
    receipt['verdict_sha256'] = hashlib.sha256(content).hexdigest()
    try:
        receipt['official_verdict'] = json.loads(content)
    except json.JSONDecodeError:
        receipt['official_verdict_error'] = 'checker output was not valid JSON'
else:
    receipt['official_verdict'] = None
    receipt['absence_note'] = 'No verdict was produced; this is not acceptance.'
receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt), flush=True)
raise SystemExit(result.returncode)
