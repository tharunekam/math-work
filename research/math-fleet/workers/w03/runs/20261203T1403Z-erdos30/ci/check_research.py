#!/usr/bin/env python3
"""Check exact research lemmas in an isolated runner. Not the OMA checker."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument('--fc', required=True, type=Path)
parser.add_argument('--lean', required=True, type=Path)
parser.add_argument('--results', required=True, type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
fc, lean, results = args.fc.resolve(), args.lean.resolve(), args.results.resolve()
results.mkdir(parents=True, exist_ok=True)
out = results / 'lib' / 'lean'
out.mkdir(parents=True, exist_ok=True)
pin = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
actual_pin = subprocess.check_output(['git', '-C', str(fc), 'rev-parse', 'HEAD'], text=True).strip()
if actual_pin != pin:
    raise SystemExit('Formal Conjectures pin mismatch')
version = subprocess.check_output([str(lean), '--version'], text=True).strip()
if '4.33.1' not in version:
    raise SystemExit('Lean version mismatch')
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(out)] + [str(p / '.lake/build/lib/lean')
    for p in sorted((fc / '.lake/packages').iterdir()) if p.is_dir()])
env['LEAN_NUM_THREADS'] = '1'
receipt = {
    'scope': 'Standalone Sidon research components only; not Erdos30.erdos_30.',
    'official_oma_verdict': None,
    'full_target_proved': False,
    'formal_conjectures_pin': actual_pin,
    'lean_version': version,
    'evidence_commit': os.environ.get('GITHUB_SHA'),
    'workflow_run_id': os.environ.get('GITHUB_RUN_ID'),
    'started_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'steps': [],
}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def save():
    (results / 'RESEARCH_KERNEL_RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')

def compile_source(source, package_root, module):
    dest = out.joinpath(*module.split('.')).with_suffix('.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    command = [str(lean), '-j1', '-M6144', '--root=' + str(package_root),
               '-o', str(dest), str(source)]
    started = time.monotonic()
    try:
        p = subprocess.run(command, cwd=package_root, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
        text, code = p.stdout, p.returncode
    except subprocess.TimeoutExpired as e:
        text = (e.stdout or b'')
        if isinstance(text, bytes):
            text = text.decode(errors='replace')
        text += '\nCHECKER_TIMEOUT\n'
        code = 124
    log = results / (module.replace('.', '_') + '.log')
    log.write_text(text)
    record = {'source': str(source), 'source_sha256': sha(source),
              'command': command, 'exit_code': code,
              'seconds': time.monotonic() - started,
              'log': log.name, 'log_sha256': sha(log)}
    if code == 0:
        record['olean_sha256'] = sha(dest)
    receipt['steps'].append(record)
    save()
    print(json.dumps(record), flush=True)
    print(text, flush=True)
    return code == 0

modules = [
    (fc / 'FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean', fc,
     'FormalConjecturesForMathlib.Combinatorics.AP.Basic'),
    (fc / 'FormalConjecturesForMathlib/Combinatorics/Basic.lean', fc,
     'FormalConjecturesForMathlib.Combinatorics.Basic'),
    (root / 'SidonTripleIncidence.lean', root, 'SidonTripleIncidence'),
    (root / 'lower/TensorSidon.lean', root / 'lower', 'TensorSidon'),
    (root / 'ci/ResearchGuard.lean', root / 'ci', 'ResearchGuard'),
]
ok = True
save()
for source, package_root, module in modules:
    if not compile_source(source, package_root, module):
        ok = False
        break

if ok:
    guard = (results / 'ResearchGuard.log').read_text()
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", guard)
    empty = re.findall(r"'([^']+)' does not depend on any axioms", guard)
    expected = re.findall(r'^#print axioms (.+)$', (root / 'ci/ResearchGuard.lean').read_text(), re.M)
    found = {name for name, _ in reports} | set(empty)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    unexpected = {a.strip() for _, names in reports for a in names.split(',')
                  if a.strip() and a.strip() not in allowed}
    ok = set(expected) == found and not unexpected
    receipt['axiom_reports'] = reports
    receipt['axiom_free'] = empty
    receipt['missing_axiom_reports'] = sorted(set(expected) - found)
    receipt['unexpected_axioms'] = sorted(unexpected)

receipt['kernel_commands_and_axiom_audit_succeeded'] = ok
receipt['completed_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
save()
sys.exit(0 if ok else 1)
