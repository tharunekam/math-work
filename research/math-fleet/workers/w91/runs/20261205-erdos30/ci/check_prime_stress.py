#!/usr/bin/env python3
"""Check two large prime-row certificates and sorted integer witnesses with pinned Lean."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import zipfile

root = Path(__file__).resolve().parent.parent
source_dir = root / 'lower/prime-row-stress'
workspace = Path(os.environ['GITHUB_WORKSPACE'])
formal = workspace / 'formal'
lean = Path(os.environ['RUNNER_TEMP']) / 'lean-4.33.1-linux/bin/lean'
results = workspace / 'stress-results'
results.mkdir(exist_ok=True)
out = results / 'lib/lean'
out.mkdir(parents=True, exist_ok=True)
prior = workspace / 'pinned-prior'
prior.mkdir(exist_ok=True)
pins = json.loads((source_dir / 'dependency-receipt.json').read_text())
sha = lambda data: hashlib.sha256(data).hexdigest()
archive = workspace / 'prior.zip'
if sha(archive.read_bytes()) != pins['artifact_sha256']:
    sys.exit('Dependency archive digest mismatch')
with zipfile.ZipFile(archive) as bundle:
    origin = json.loads(bundle.read('RESEARCH_KERNEL_RECEIPT.json'))
    assert origin['evidence_commit'] == pins['commit'] and int(origin['workflow_run_id']) == pins['run']
    assert sha(lean.read_bytes()) == origin['lean_binary_sha256']
    for directory, key in [(formal,'formal_conjectures_pin'), (formal / '.lake/packages/mathlib','mathlib_pin')]:
        assert subprocess.check_output(['git','-C',str(directory),'rev-parse','HEAD'], text=True).strip() == origin[key]
    restored = set()
    for step in origin['steps']:
        if step['exit_code']:
            continue
        name = Path(step['source']).stem
        data = bundle.read('lib/lean/' + name + '.olean')
        assert sha(data) == step['olean_sha256']
        if name in pins['dependencies']:
            assert all(step[k] == v for k,v in pins['dependencies'][name].items())
        (prior / (name + '.olean')).write_bytes(data)
        restored.add(name)
    assert set(pins['dependencies']) <= restored
version = subprocess.check_output([str(lean),'--version'],text=True).strip()
assert '4.33.1' in version
env = os.environ.copy()
env['LEAN_NUM_THREADS'] = '1'
env['LEAN_PATH'] = ':'.join(str(p) for p in [out, prior, formal / '.lake/build/lib/lean',
    *(d / '.lake/build/lib/lean' for d in sorted((formal / '.lake/packages').iterdir()) if d.is_dir())])
receipt = dict(source_commit=os.environ['GITHUB_SHA'], workflow_run_id=os.environ['GITHUB_RUN_ID'],
    lean=version, lean_binary_sha256=origin['lean_binary_sha256'],
    formal_conjectures_pin=origin['formal_conjectures_pin'], mathlib_pin=origin['mathlib_pin'],
    dependency_receipt=pins, steps=[], passed=False)
modules = ['CheckpointPowerCertificate', 'PrimeRow29989', 'PrimeRow315589', 'SortedSidonCertificate', 'SortedSidonExamples', 'RowSidonCertificate', 'FiniteSidonSources', 'SidonCropBounds', 'FiniteSidonCrop006to013', 'FiniteSidonCrop014to021', 'FiniteSidonCrop022to029', 'FiniteSidonCrop030to037', 'FiniteSidonCrop038to045', 'FiniteSidonCrop046to053', 'FiniteSidonCrop054to061', 'FiniteSidonCrop062to069', 'FiniteSidonCrop070to077', 'FiniteSidonCrop078to085', 'FiniteSidonCrop086to093', 'FiniteSidonCrop094to101', 'FiniteSidonCrop102to109', 'FiniteSidonCrop110to117', 'FiniteSidonCrop118to125', 'FiniteSidonCrop126to133', 'FiniteSidonCrop134to141', 'FiniteSidonCrop142to149', 'FiniteSidonCrop150to157', 'FiniteSidonCrop158to165', 'FiniteSidonCrop166to173', 'FiniteSidonCrop174to181', 'FiniteSidonCrop182to189', 'FiniteSidonCrop190to197', 'FiniteSidonCrop198to199', 'FiniteSidonFamily', 'StressGuard']
for module in modules:
    src = source_dir / (module + '.lean')
    body = src.read_bytes()
    if module != 'StressGuard' and re.search(rb'\b(?:sorry|admit|axiom|unsafe|partial|native_decide|sorryAx)\b',body):
        sys.exit('Forbidden token in ' + module)
    output = out / (module + '.olean')
    command = [str(lean),'-j1','-M6144','--root='+str(source_dir),'-o',str(output),str(src)]
    start = time.monotonic()
    timeout = 900 if module in {'FiniteSidonSources', 'FiniteSidonFamily'} else 300
    try:
        call = subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,timeout=timeout)
        log, code = call.stdout, call.returncode
    except subprocess.TimeoutExpired as error:
        log, code = (error.stdout or b'') + f'\nTimed out after {timeout} seconds\n'.encode(), 124
    (results / (module + '.log')).write_bytes(log)
    step = dict(module=module,command=command,exit_code=code,seconds=time.monotonic()-start,
        source_sha256=sha(body),stdout_sha256=sha(log),log=module+'.log')
    if code == 0:
        step['olean_sha256'] = sha(output.read_bytes())
    receipt['steps'].append(step)
    print(json.dumps(step),flush=True)
    if log:
        print(log.decode(errors='replace'),flush=True)
    (results / 'STRESS_KERNEL_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
permitted = {'propext','Classical.choice','Quot.sound'}
guard_log = (results/'StressGuard.log').read_text()
expected = set(re.findall(r'^#print axioms (\S+)$',(source_dir/'StressGuard.lean').read_text(),re.M))
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",guard_log)
free = re.findall(r"'([^']+)' does not depend on any axioms",guard_log)
received = set(free) | {name for name,_ in reports}
receipt.update(expected=sorted(expected), missing=sorted(expected-received), axiom_free=free,
    unexpected=sorted({a.strip() for _,xs in reports for a in xs.split(',')}-permitted),
    axiom_reports=reports)
receipt['passed'] = (len(expected)==253 and received==expected and not receipt['unexpected']
    and len(reports) + len(free) == len(expected)
    and not re.sub(r"^'[^'\n]+' (?:depends on axioms: \[[\w.]+(?:,\s*[\w.]+)*\]|does not depend on any axioms)[ \t]*$", '', guard_log, flags=re.M).strip()
    and all(s['exit_code']==0 for s in receipt['steps'])
    and all((results/s['log']).stat().st_size==0 for s in receipt['steps'] if s['module']!='StressGuard'))
(results / 'STRESS_KERNEL_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
sys.exit(0 if receipt['passed'] else 1)
