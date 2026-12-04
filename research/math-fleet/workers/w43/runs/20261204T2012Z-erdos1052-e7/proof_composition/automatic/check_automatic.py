"""Run each zero-payload fixture with the pinned compiler and retain its receipt."""
from datetime import datetime, timezone
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

directory = Path(__file__).resolve().parent
workspace = next(p for p in directory.parents if (p / 'lean-env/environment.sh').is_file())
audit = workspace / 'audit'
build = audit / 'seven-automatic-build'
build.mkdir(exist_ok=True)
runner_path = directory.parent / 'sharp/check_pilot.py'
spec = importlib.util.spec_from_file_location('runner', runner_path)
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
deps = ['rank-packing-build','seven-strong-data-build','seven-data-split-build','seven-sharp-build','fermat-composite-build']
env = dict(os.environ)
env['LEAN_PATH'] = ':'.join([str(build), *(str(audit / dep) for dep in deps), env.get('LEAN_PATH','')])
version = subprocess.check_output(['lean','--version'],env=env,text=True).strip()
for module in sys.argv[1:] or ['AutomaticCutoff','InitialAuto','EightAuto']:
    row = runner.compile_one(directory / (module+'.lean'),build,env,2048,180)
    axioms = [line for line in row['stdout'].splitlines() if 'depends on axioms' in line]
    clean = (row['exit_status'] == 0 and not row['timed_out']
             and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'])
    if module != 'AutomaticCutoff':
        clean = clean and len(axioms) == 2 and all(
            line.endswith('[propext, Quot.sound]') for line in axioms)
    receipt = dict(row, status='PASS' if clean else 'FAIL', lean_version=version,
                   completed_utc=datetime.now(timezone.utc).isoformat(),
                   dependencies={str(p.relative_to(audit)):runner.sha(p) for p in [
                       audit/'rank-packing-build/RankPacking.olean',
                       audit/'seven-strong-data-build/SevenHighStrongData.olean',
                       audit/'seven-data-split-build/SevenHighData.olean']},
                   driver_sha256=runner.sha(Path(__file__)))
    (directory/(module+'.receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:receipt[k] for k in ('module','status','exit_status','elapsed_seconds','peak_rss_kib','stdout','stderr')}),flush=True)
    if not clean:
        sys.exit(1)
