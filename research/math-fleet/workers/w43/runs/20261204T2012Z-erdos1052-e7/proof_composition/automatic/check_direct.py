"""Verify the direct traversal theorem and its selected concrete applications."""
from datetime import datetime, timezone
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
workspace = next(p for p in here.parents if (p/'lean-env/environment.sh').is_file())
audit = workspace/'audit'
build = audit/'seven-automatic-build'
build.mkdir(exist_ok=True)
spec = importlib.util.spec_from_file_location('runner',here.parent/'sharp/check_pilot.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
dirs = ['seven-automatic-build','rank-packing-build','seven-strong-data-build',
        'seven-data-split-build','seven-sharp-build','fermat-composite-build']
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([*(str(audit/x) for x in dirs),env['LEAN_PATH']])
version = subprocess.check_output(['lean','--version'],text=True,env=env).strip()
expected = {'DirectCheck':['Direct.checked'],
            'DirectInitial':['DirectInitial.traversed','DirectInitial.certificate_checked'],
            'DirectSibling':['DirectSibling.traversed','DirectSibling.certificate_checked']}
for name in sys.argv[1:] or expected:
    row = runner.compile_one(here/(name+'.lean'),build,env,2048,240)
    report = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row['stdout'])
    names = {n for n,_ in report}
    approved = {'propext','Quot.sound','Classical.choice'}
    passed = (row['exit_status']==0 and row['source_unchanged_during_compile']
              and not row['forbidden_tokens_outside_comments'] and not row['timed_out']
              and names=={'SevenHigh.AutomaticCutoff.'+x for x in expected[name]}
              and all(set(ax.split(', '))<=approved for _,ax in report))
    imports = ['AutomaticCutoff' if name=='DirectCheck' else 'DirectCheck']
    row.update(status='PASS' if passed else 'FAIL',lean_version=version,axioms=report,
               completed_utc=datetime.now(timezone.utc).isoformat(),driver_sha256=runner.sha(Path(__file__)),
               imports={x:runner.sha(build/(x+'.olean')) for x in imports})
    (here/(name+'.receipt.json')).write_text(json.dumps(row,indent=2)+'\n')
    print(json.dumps({k:row[k] for k in ('module','status','elapsed_seconds','peak_rss_kib','stdout','stderr')}),flush=True)
    if not passed:
        sys.exit(1)
