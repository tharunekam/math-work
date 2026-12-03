"""Compile the pinned Jones dependency graph with auditable per-module receipts.

Every compiler invocation uses the fleet's original shared runtime lock.  This
script never installs dependencies or changes the shared Lean runtime.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PLAN = json.loads((ROOT / 'build-plan.json').read_text())
LOGS = ROOT / 'logs'
LOGS.mkdir(exist_ok=True)
RECEIPT = ROOT / 'build-receipts.json'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def source(module):
    return ROOT / (module.replace('.', '/') + '.lean')

def dependencies(module):
    return [m for m in re.findall(r'^(?:public )?import(?: all)?\s+([A-Za-z0-9_.]+)',
            source(module).read_text(), re.M) if m.startswith('EuclideanMidpointRigidity.')]

def order_for(targets):
    ordered, seen = [], set()
    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for dep in dependencies(m):
            visit(dep)
        ordered.append(m)
    for target in targets:
        visit(target)
    return ordered

parser = argparse.ArgumentParser()
parser.add_argument('--only', action='append', default=[])
args = parser.parse_args()
targets = args.only or ['EuclideanMidpointRigidity.GeodesicBVP', 'EuclideanMidpointRigidity.Rigidity']
ordered = order_for(targets)
receipts = json.loads(RECEIPT.read_text()) if RECEIPT.exists() else {
    'source_commit': PLAN['source_commit'], 'target_lean': PLAN['target_lean'],
    'target_mathlib': PLAN['target_mathlib'], 'modules': {},
    'status': 'partial', 'stock_oma_checker_run': False}
print(json.dumps({'started_at': stamp(), 'planned_modules': len(ordered), 'targets': targets}), flush=True)
for index, module in enumerate(ordered, 1):
    src = source(module)
    out = src.with_suffix('.olean')
    log = LOGS / (module + '.log')
    inputs = {'source_sha256': digest(src),
              'dependency_oleans': {d: digest(source(d).with_suffix('.olean')) for d in dependencies(module)}}
    old = receipts['modules'].get(module, {})
    if (old.get('exit_code') == 0 and old.get('inputs') == inputs and out.exists()
            and old.get('olean_sha256') == digest(out)):
        continue
    started = stamp()
    tick = time.monotonic()
    command = ['bash', str(ROOT / 'run.sh'), str(src.relative_to(ROOT)),
               '-o', str(out.relative_to(ROOT))]
    with log.open('w') as stream:
        process = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    entry = {'inputs': inputs, 'started_at': started, 'finished_at': stamp(),
             'elapsed_seconds': round(time.monotonic() - tick, 3), 'exit_code': process.returncode,
             'command': command, 'log': str(log.relative_to(ROOT)), 'log_sha256': digest(log)}
    if process.returncode == 0:
        entry['olean_sha256'] = digest(out)
    receipts['modules'][module] = entry
    receipts['updated_at'] = stamp()
    receipts['status'] = 'deferred_runtime_lease' if process.returncode == 75 else 'partial'
    RECEIPT.write_text(json.dumps(receipts, indent=2) + '\n')
    print(json.dumps({'index': index, 'total': len(ordered), 'module': module,
                      'exit_code': process.returncode, 'seconds': entry['elapsed_seconds']}), flush=True)
    if process.returncode:
        print(log.read_text()[-7000:], flush=True)
        sys.exit(process.returncode)
receipts['status'] = 'selected_modules_compiled'
receipts['last_completed_targets'] = targets
receipts['updated_at'] = stamp()
RECEIPT.write_text(json.dumps(receipts, indent=2) + '\n')
print(json.dumps({'completed_at': stamp(), 'compiled_modules': len(ordered),
                  'stock_oma_checker_run': False}), flush=True)
