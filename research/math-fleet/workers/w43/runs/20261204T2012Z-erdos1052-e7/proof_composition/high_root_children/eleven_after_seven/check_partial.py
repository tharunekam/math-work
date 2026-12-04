"""Check the partial certificate and record the dependency and source hashes."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument('phase', choices=['data', 'sound'])
args = parser.parse_args()
root = Path(__file__).resolve().parent
workspace = next(p for p in root.parents if (p/'lean-env/environment.sh').exists())
run = root.parents[2]
output = workspace / 'audit' / ('eleven-siblings-' + args.phase)
output.mkdir(exist_ok=True)
spec = importlib.util.spec_from_file_location('runner', root.parents[1] / 'sharp/check_pilot.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
strong = workspace / 'audit/seven-strong-data-build'
split = workspace / 'audit/seven-data-split-build'
original = workspace / 'audit/seven-sharp-build'
fermat = workspace / 'audit/fermat-composite-build'
bridge = workspace / 'lean-env/w43-bridge/build'
narrow = args.phase == 'data'
paths = [output,strong,split,original,fermat] if narrow else [output,original,fermat,bridge]
environment = dict(os.environ)
environment['LEAN_PATH'] = ':'.join(map(str,paths)) + ':' + environment['LEAN_PATH']
module = 'ElevenSiblings' + args.phase.title()
source = root / (module + '.lean')
row = runner.compile_one(source, output, environment, 2048 if narrow else 6144, 280 if narrow else 1000)
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", row['stdout'])
unknown = {a.strip() for _, deps in reports for a in deps.split(',') if a.strip() not in {'propext', 'Quot.sound', 'Classical.choice'}}
expected = {'SevenHigh.ElevenSiblings.checked'} if narrow else {'SevenHigh.ElevenSiblings.checked', 'SevenHigh.ElevenSiblings.residual'}
passed = row['exit_status'] == 0 and not row['timed_out'] and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] and not unknown and {name for name, _ in reports} == expected
sha = runner.sha
receipt = {'status': 'PASS' if passed else 'FAIL', 'completed_utc':datetime.now(timezone.utc).isoformat(), 'lean_version':subprocess.check_output(['lean','--version'],text=True,env=environment).strip(), 'command':row, 'axiom_reports':reports, 'unapproved_axioms':sorted(unknown), 'driver_sha256':sha(Path(__file__)), 'generator_sha256':sha(root/'build_partial.py'), 'checkpoint_sha256':{str(p):sha(root/f'child_{p}/checkpoint.json') for p in [19,29,31]}, 'strong_source_sha256':sha(run/'optimized/SevenHighStrong.lean'), 'strong_object_sha256':sha(strong/'SevenHighStrongData.olean' if narrow else original/'SevenHighStrong.olean'), 'closed_sibling_nodes':58, 'residual_primes':[13,17]}
(root / (args.phase+'.receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt['status'],row['elapsed_seconds'],row['peak_rss_kib'],row['stdout'],row['stderr'],flush=True)
raise SystemExit(0 if passed else 1)
