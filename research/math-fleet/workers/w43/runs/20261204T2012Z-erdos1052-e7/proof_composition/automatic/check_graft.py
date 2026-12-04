"""Audit the two generic fuel and hole-composition lemmas on the pinned compiler."""
from datetime import datetime, timezone
import importlib.util
import json
import os
from pathlib import Path
import subprocess
here=Path(__file__).resolve().parent
workspace=next(p for p in here.parents if (p/'lean-env/environment.sh').is_file())
audit=workspace/'audit'
build=audit/'seven-automatic-build'
spec=importlib.util.spec_from_file_location('runner',here.parent/'sharp/check_pilot.py')
runner=importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
env=os.environ.copy()
dirs=['seven-automatic-build','rank-packing-build','seven-strong-data-build','seven-data-split-build','seven-sharp-build','fermat-composite-build']
env['LEAN_PATH']=':'.join([*(str(audit/d) for d in dirs),env['LEAN_PATH']])
result=runner.compile_one(here/'DirectGraft.lean',build,env,1536,60)
expect={f"'SevenHigh.AutomaticCutoff.Direct.{s}' depends on axioms: [propext, Quot.sound]" for s in ['more_fuel','graft']}
passed=result['exit_status']==0 and set(result['stdout'].splitlines())==expect and not result['forbidden_tokens_outside_comments']
result.update(status='PASS' if passed else 'FAIL', lean_version=subprocess.check_output(['lean','--version'],text=True,env=env).strip(), completed_utc=datetime.now(timezone.utc).isoformat(), imported_direct_sha256=runner.sha(build/'DirectCheck.olean'))
(here/'DirectGraft.receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(result['status'],result['elapsed_seconds'])
raise SystemExit(0 if passed else 1)
