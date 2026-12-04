"""Run inside `lake env python3` from the pinned Formal Conjectures checkout."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import sys

source=Path(sys.argv[1]).resolve()
root=Path(__file__).resolve().parent
runtime=root.parents[1]
env=os.environ.copy()
env['LEAN_PATH']=str(root.parent/'support')+os.pathsep+env.get('LEAN_PATH','')
before=source.read_bytes();start=datetime.datetime.now(datetime.timezone.utc).isoformat()
command=['lean',str(source)]
version=subprocess.run(['lean','--version'],env=env,capture_output=True,text=True,check=True).stdout.strip()
p=subprocess.run(command,env=env,capture_output=True,text=True)
receipt={'scope':'Generated conditional polynomial certificate leaf only; no complete H2 coverage claim.',
         'source_path':str(source),'source_sha256':hashlib.sha256(before).hexdigest(),
         'source_unchanged':before==source.read_bytes(),'command':command,
         'outer_command':['lake','env','python3',str(Path(__file__).resolve()),str(source)],
         'cwd':str(Path.cwd()),'extra_LEAN_PATH':str(root.parent/'support'),
         'started_utc':start,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
         'lean_version':version,
         'formal_conjectures_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
         'mathlib_commit':subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip(),
         'exit_code':p.returncode,'stdout':p.stdout,'stderr':p.stderr}
source.with_suffix('.stdout').write_text(p.stdout);source.with_suffix('.stderr').write_text(p.stderr)
source.with_suffix('.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k not in ['stdout','stderr']}),flush=True)
print(p.stdout[-8000:],flush=True)
print(p.stderr[-1000:],flush=True)
sys.exit(p.returncode)
