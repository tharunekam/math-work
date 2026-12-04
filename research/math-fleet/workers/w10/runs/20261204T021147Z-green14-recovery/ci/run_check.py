import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--packet', type=Path, required=True)
parser.add_argument('--formal', type=Path, required=True)
parser.add_argument('--results', type=Path, required=True)
parser.add_argument('--commit', required=True)
args = parser.parse_args()
packet, formal, results = args.packet.resolve(), args.formal.resolve(), args.results.resolve()
results.mkdir(parents=True, exist_ok=True)
request = json.loads((packet / 'ci/request.json').read_text())
assert request['formal_revision'] == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert subprocess.check_output(['git', '-C', str(formal), 'rev-parse', 'HEAD'], text=True).strip() == request['formal_revision']
sources = formal / 'Green14Recovery'
sources.mkdir()
for item in request['sources']:
    name = item['name']
    assert re.fullmatch(r'[A-Za-z][A-Za-z0-9]*\.lean', name)
    raw = (packet / 'lean' / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == item['sha256'], name
    (sources / name).write_bytes(raw)
    (results / name).write_bytes(raw)
(results / 'request.json').write_bytes((packet / 'ci/request.json').read_bytes())
env = dict(os.environ)
env['LEAN_PATH'] = str(sources) + (':' + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
records = []
for name in request['compile_order']:
    assert any(x['name'] == name for x in request['sources'])
    command = ['lake', 'env', 'lean', '-j1', '-DElab.async=false', '-M7000', '-o', str(sources / (name[:-5] + '.olean')), str(sources / name)]
    started = time.monotonic()
    with (results / (name + '.log')).open('wb') as output:
        try:
            status = subprocess.run(command, cwd=formal, env=env, stdout=output, stderr=subprocess.STDOUT, timeout=request['module_timeout_seconds']).returncode
        except subprocess.TimeoutExpired:
            status = 124
    records.append({'source': name, 'command': command, 'exit_code': status, 'seconds': round(time.monotonic() - started, 3)})
    print(json.dumps(records[-1]), flush=True)
    if status:
        break
ok = len(records) == len(request['compile_order']) and all(x['exit_code'] == 0 for x in records)
axiom_log = (results / 'SearchSmoke.lean.log').read_text() if (results / 'SearchSmoke.lean.log').exists() else ''
reports = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', axiom_log, re.S)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
axioms = sorted({x.strip() for report in reports for x in report.split(',') if x.strip()})
axioms_ok = len(reports) == 2 and set(axioms) <= allowed and 'sorryAx' not in axiom_log
receipt = {'kind': 'research_helper_kernel_check', 'evidence_commit': args.commit, 'formal_revision': request['formal_revision'], 'phase': request['phase'], 'records': records, 'compile_success': ok, 'guard_axioms': axioms, 'guard_axiom_reports': len(reports), 'axioms_allowed': axioms_ok, 'full_target_checked': False, 'official_checker_verdict': None, 'upstream_acceptance': False}
(results / 'kernel-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt), flush=True)
raise SystemExit(0 if ok and axioms_ok else 1)
