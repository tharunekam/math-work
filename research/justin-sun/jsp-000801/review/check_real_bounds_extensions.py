"""Check the real-threshold extensions against independently verified bases.

All reused objects come from the root reviewer's prior clean compilation,
never from the author's build. Exact source and dependency pins are checked.
New modules compile into an isolated directory under the shared runtime lock.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

p = argparse.ArgumentParser()
p.add_argument('--runtime', type=Path, required=True)
p.add_argument('--lock-wrapper', type=Path, required=True)
p.add_argument('--prior', type=Path, required=True)
p.add_argument('--partial', type=Path, required=True)
p.add_argument('--out', type=Path, required=True)
args = p.parse_args()
root = Path(__file__).resolve().parents[1]
source = root / 'verified-real-bounds'
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
(out / 'objects').mkdir()
(out / 'logs').mkdir()
fc = args.runtime / 'formal-conjectures'
ml = fc / '.lake/packages/mathlib'
fc_pin = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
ml_pin = '0df444a360eaa60ab8c11dca51a86af692955474'
for directory, pin in [(fc, fc_pin), (ml, ml_pin)]:
    assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=directory, text=True).strip() == pin
lean = args.runtime / 'lean-4.33.1-linux/bin/lean'
version = subprocess.check_output([str(lean), '--version'], text=True).strip()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

manifest = {}
for line in (source / 'SHA256SUMS').read_text().splitlines():
    h, name = line.split(maxsplit=1)
    name = name.lstrip('*')
    assert digest(source / name) == h, name
    manifest[name] = h

receipt = {'started_at': dt.datetime.now(dt.timezone.utc).isoformat(),
           'compiler': version, 'formal_conjectures_commit': fc_pin, 'mathlib_commit': ml_pin,
           'source_manifest': manifest, 'author_build_objects_used': False,
           'reused_root_verified_modules': [], 'new_compilations': [],
           'complete_lean_proof': False, 'whole_problem_solved': False}
done = set()
for prior in [args.prior, args.partial]:
    proof = json.loads((prior / 'RECEIPT.json').read_text())
    assert proof['compiler'] == version
    assert proof['formal_conjectures_commit'] == fc_pin and proof['mathlib_commit'] == ml_pin
    for module in proof['modules']:
        name = module['name']
        if name in done or module['exit_code'] != 0:
            continue
        if manifest.get(name + '.lean') != proof['source_manifest'].get(name + '.lean'):
            continue
        objects = sorted((prior / 'objects').glob(name + '.*'))
        assert any(p.name == name + '.olean' for p in objects), name
        for obj in objects:
            shutil.copyfile(obj, out / 'objects' / obj.name)
        shutil.copyfile(prior / 'logs' / (name + '.log'), out / 'logs' / (name + '.log'))
        receipt['reused_root_verified_modules'].append({
            'name': name, 'source_sha256': manifest[name + '.lean'],
            'prior_receipt_sha256': digest(prior / 'RECEIPT.json'),
            'objects': {obj.name: digest(obj) for obj in objects}})
        done.add(name)

dependencies = {
    'Positive7Defs': [], 'Positive7Tree': ['Positive7Defs'],
    'PositiveSeven': ['Positive7Tree', 'Sextuple'], 'MaximumBasis': [],
    'PositiveFourteen': ['OddEight', 'PositiveSeven', 'MaximumBasis'],
    'BakkaouiThirteen': ['RealWitness', 'PositiveFourteen'],
    'RationalModel': [], 'PositiveModel': ['RationalModel'],
    'RealFourteen': ['PositiveFourteen', 'PositiveModel'],
    'SignPigeonhole': [], 'RealTwentyEight': ['RealFourteen', 'SignPigeonhole']}
assert len(done) == 18, sorted(done)
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(map(str, [out / 'objects', fc / '.lake/build/lib/lean'] +
    sorted(fc.glob('.lake/packages/*/.lake/build/lib/lean'))))

def compile_module(name):
    cmd = ['bash', str(args.lock_wrapper), 'shared', str(args.runtime), '--',
           str(lean), '-R', str(source), '-o', str(out / 'objects' / (name + '.olean')),
           str(source / (name + '.lean'))]
    start = time.monotonic()
    r = subprocess.run(cmd, cwd=source, env=env, capture_output=True, text=True)
    raw = r.stdout + r.stderr
    (out / 'logs' / (name + '.log')).write_text(raw)
    record = {'name': name, 'exit_code': r.returncode, 'seconds': time.monotonic() - start,
              'log_sha256': hashlib.sha256(raw.encode()).hexdigest(), 'command': cmd}
    print(name, 'exit', r.returncode, 'seconds', round(record['seconds'], 2), flush=True)
    if r.returncode:
        print(raw, flush=True)
    return record

pending = set(dependencies)
running = {}
with ThreadPoolExecutor(max_workers=2) as pool:
    while pending or running:
        ready = sorted(name for name in pending if set(dependencies[name]) <= done)
        for name in ready[:2 - len(running)]:
            running[pool.submit(compile_module, name)] = name
            pending.remove(name)
        assert running, ('dependency deadlock', pending, done)
        completed, _ = wait(running, return_when=FIRST_COMPLETED)
        for future in completed:
            name = running.pop(future)
            result = future.result()
            receipt['new_compilations'].append(result)
            (out / 'RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
            assert result['exit_code'] == 0, name
            done.add(name)

assert len(done) == 29
for name, h in manifest.items():
    assert digest(source / name) == h, name
final = '\n'.join((out / 'logs' / (name + '.log')).read_text()
                  for name in ['RealFourteen', 'RealTwentyEight', 'BakkaouiThirteen'])
for name in ['JSP801.fourteen_positive_reals', 'JSP801.twenty_eight_reals',
             'JSP801.PositiveFourteen.bakkaoui_exact',
             'JSP801.PositiveFourteen.real_twenty_seven_upper']:
    assert name in final, name
assert 'sorryAx' not in final
receipt['completed_at'] = dt.datetime.now(dt.timezone.utc).isoformat()
receipt['complete_lean_proof'] = True
receipt['modules_verified'] = len(done)
receipt['final_axiom_report'] = final
receipt['prose_correction'] = 'The frozen README says decreasing positive sum; the actual all-even proof decreases a maximum bound A.sup Int.toNat.'
(out / 'RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
print('PASS: sharp real thresholds with all local modules independently verified', flush=True)
