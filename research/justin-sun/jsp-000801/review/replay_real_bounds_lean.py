"""Compile the frozen sharp real thresholds in a fresh output directory.

Uses the prepared shared runtime read-only, with its shared build lock. Every
local imported module is rebuilt from the frozen sources. No preexisting local
research olean directory is on LEAN_PATH.
"""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

p = argparse.ArgumentParser()
p.add_argument('--runtime', type=Path, required=True)
p.add_argument('--lock-wrapper', type=Path, required=True)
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

def git_head(path):
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=path, text=True).strip()

assert git_head(fc) == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert git_head(ml) == '0df444a360eaa60ab8c11dca51a86af692955474'
lean = args.runtime / 'lean-4.33.1-linux/bin/lean'
version = subprocess.check_output([str(lean), '--version'], text=True).strip()
manifest = {}
for line in (source / 'SHA256SUMS').read_text().splitlines():
    digest, name = line.split(maxsplit=1)
    name = name.lstrip('*')
    assert hashlib.sha256((source / name).read_bytes()).hexdigest() == digest, name
    manifest[name] = digest
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(map(str, [out / 'objects', fc / '.lake/build/lib/lean'] +
    sorted(fc.glob('.lake/packages/*/.lake/build/lib/lean'))))
modules = 'Witness RealWitness Sextuple RelationNormals OddSmallWitness Odd8Defs Odd8Five Odd8Tree0 Odd8Tree1 Odd8Tree2 Odd8Tree3 Odd8Tree4 Odd8Tree5 Odd8Tree6 Odd8Tree7 Odd8Tree8 Odd8Tree OddEight Positive7Defs Positive7Tree PositiveSeven MaximumBasis PositiveFourteen BakkaouiThirteen RationalModel PositiveModel RealFourteen SignPigeonhole RealTwentyEight'.split()
receipt = {'started_at': dt.datetime.now(dt.timezone.utc).isoformat(),
           'compiler': version, 'formal_conjectures_commit': git_head(fc),
           'mathlib_commit': git_head(ml), 'source_manifest': manifest,
           'clean_output_directory': str(out / 'objects'),
           'local_cached_objects_used': False, 'modules': [],
           'complete_lean_proof': False, 'whole_problem_solved': False}
for module in modules:
    cmd = ['bash', str(args.lock_wrapper), 'shared', str(args.runtime), '--',
           str(lean), '-R', str(source), '-o', str(out / 'objects' / (module + '.olean')),
           str(source / (module + '.lean'))]
    start = time.monotonic()
    r = subprocess.run(cmd, cwd=source, env=env, capture_output=True, text=True)
    raw = r.stdout + r.stderr
    (out / 'logs' / (module + '.log')).write_text(raw)
    receipt['modules'].append({'name': module, 'exit_code': r.returncode,
                              'seconds': time.monotonic() - start,
                              'log_sha256': hashlib.sha256(raw.encode()).hexdigest(),
                              'command': cmd})
    (out / 'RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(module, 'exit', r.returncode, 'seconds', round(time.monotonic() - start, 2), flush=True)
    assert r.returncode == 0, raw
for name, digest in manifest.items():
    assert hashlib.sha256((source / name).read_bytes()).hexdigest() == digest, name
final_log = (out / 'logs/RealFourteen.log').read_text() + (out / 'logs/RealTwentyEight.log').read_text() + (out / 'logs/BakkaouiThirteen.log').read_text()
for declaration in ['JSP801.fourteen_positive_reals', 'JSP801.twenty_eight_reals',
                    'JSP801.PositiveFourteen.bakkaoui_exact',
                    'JSP801.PositiveFourteen.real_twenty_seven_upper']:
    assert declaration in final_log, declaration
assert 'sorryAx' not in final_log
receipt['completed_at'] = dt.datetime.now(dt.timezone.utc).isoformat()
receipt['complete_lean_proof'] = True
receipt['statement'] = 'Fourteen distinct positive reals or twenty-eight arbitrary distinct reals force a five-element AddDissociated subset; both thresholds are sharp.'
receipt['final_axiom_report'] = final_log
receipt['prose_correction'] = 'The all-even integer reduction decreases a maximum bound, not the sum stated in the frozen README; the Lean source uses A.sup Int.toNat.'
(out / 'RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')
print('PASS: complete sharp real thresholds, fresh local object files', flush=True)
