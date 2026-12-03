#!/usr/bin/env python3
"""Standalone research verification; this is not the OMA submission checker."""
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parent
RUNTIME = Path('/workspace/scratch/993f2fea07fd/lean-env')
FC = RUNTIME / 'fc'
LEAN = RUNTIME / 'lean-4.33.1-linux/bin/lean'
OUT = ROOT / 'lean-build'
OUT.mkdir(exist_ok=True)
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(OUT)] + [str(p / '.lake/build/lib/lean')
    for p in sorted((FC / '.lake/packages').iterdir()) if p.is_dir()])
env['LEAN_NUM_THREADS'] = '1'
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

locks = []
for p in [RUNTIME / 'runtime.lock',
          Path('/workspace/scratch/9b970b7031c0/lean-runtime/runtime.lock')]:
    fd = p.open('r')
    deadline = time.monotonic() + 30
    while True:
        try:
            fcntl.flock(fd.fileno(), fcntl.LOCK_SH | fcntl.LOCK_NB)
            locks.append(fd)
            break
        except BlockingIOError:
            if time.monotonic() >= deadline:
                raise SystemExit('runtime lock busy; no verification result')
            time.sleep(0.2)

receipt = {
    'scope': 'Standalone exact Sidon triple-incidence lemmas; not the full Erdős 30 theorem.',
    'official_oma_verdict': None,
    'formal_conjectures_pin': subprocess.check_output(
        ['git', '-C', str(FC), 'rev-parse', 'HEAD'], text=True).strip(),
    'lean_version': subprocess.check_output([str(LEAN), '--version'], text=True).strip(),
    'started_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'shared_dependencies_read_only': True,
    'steps': [],
}

def run(source, package_root, module, name):
    dest = OUT.joinpath(*module.split('.')).with_suffix('.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    command = [str(LEAN), '-j1', '-M2048', '--root=' + str(package_root),
               '-o', str(dest), str(source)]
    start = time.monotonic()
    p = subprocess.run(command, env=env, cwd=package_root, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    log = ROOT / (name + '.log')
    log.write_text(p.stdout)
    step = {'source': str(source), 'source_sha256': sha(source), 'command': command,
            'exit_code': p.returncode, 'seconds': time.monotonic() - start,
            'log': log.name, 'log_sha256': sha(log)}
    receipt['steps'].append(step)
    print(json.dumps({'step': name, 'exit_code': p.returncode, 'seconds': step['seconds'],
                      'output': p.stdout[-5000:]}), flush=True)
    return p.returncode == 0

ok = True
for module in ['FormalConjecturesForMathlib.Combinatorics.AP.Basic',
               'FormalConjecturesForMathlib.Combinatorics.Basic']:
    source = FC.joinpath(*module.split('.')).with_suffix('.lean')
    if not run(source, FC, module, module.replace('.', '_')):
        ok = False
        break

if ok:
    ok = run(ROOT / 'SidonTripleIncidence.lean', ROOT,
             'SidonTripleIncidence', 'incidence-proof')
if ok:
    guard = ROOT / 'IncidenceGuard.lean'
    guard.write_text('''import SidonTripleIncidence

example {A : Set ℕ} (hA : IsSidon A) {u v w : ℕ}
    (huv : 0 < u + v) (hvw : 0 < v + w) :
    (MathFleet.SidonTripleIncidence.Triple A u v ∧
      MathFleet.SidonTripleIncidence.Triple A (u + v) w) ↔
    (MathFleet.SidonTripleIncidence.Triple A u (v + w) ∧
      MathFleet.SidonTripleIncidence.Triple A v w) :=
  @MathFleet.SidonTripleIncidence.triple_associativity A hA u v w huv hvw

#print axioms MathFleet.SidonTripleIncidence.equal_start_of_equal_positive_difference
#print axioms MathFleet.SidonTripleIncidence.left_gluing
#print axioms MathFleet.SidonTripleIncidence.right_gluing
#print axioms MathFleet.SidonTripleIncidence.triple_associativity
#print axioms MathFleet.SidonTripleIncidence.triple_start_unique
''')
    ok = run(guard, ROOT, 'IncidenceGuard', 'incidence-guard')

receipt['kernel_commands_succeeded'] = ok
receipt['proof_sha256'] = sha(ROOT / 'SidonTripleIncidence.lean')
receipt['completed_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
(ROOT / 'INCIDENCE_KERNEL_RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
raise SystemExit(0 if ok else 1)
