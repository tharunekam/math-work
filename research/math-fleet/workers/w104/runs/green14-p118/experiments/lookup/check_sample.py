"""Generate and check independently callable theorems for pinned original residuals."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

here = Path(__file__).resolve().parent
args = argparse.ArgumentParser()
args.add_argument('--paths', type=Path, required=True)
args.add_argument('--build', type=Path, required=True)
args.add_argument('--lean', type=Path, required=True)
args.add_argument('identifiers', nargs='+', type=int)
config = args.parse_args()
paths = json.loads(config.paths.read_text())
plans = json.loads((here/'plans.json').read_text())
build = config.build.resolve()
for i in config.identifiers:
    name = f'LookupCase{i}'
    pins = [(118,True),(217,True),*((p,False) for p in range(108,118)),*paths[str(i)]]
    pin_list = ','.join(f'({p},{str(v).lower()})' for p,v in pins)
    hints = ','.join(str(v if v >= 0 else 255) for v in plans.get(str(i),[]))
    text = f'''import LookupPins
namespace Green14Lookup.{name}
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pins : List (Fin 218 × Bool) := [{pin_list}]
theorem no_coloring : ∀ c : Nat → Bool, NoRedTriples c → NoBlueRuns c → fitsPins c pins → False :=
  solve_pins pins #[{hints}] 218 (by decide +kernel)
#print axioms no_coloring
end Green14Lookup.{name}
'''
    (build/(name+'.lean')).write_text(text)
    command = [str(config.lean.resolve()), '-M', '850','-j1','-o',name+'.olean',name+'.lean']
    start = time.monotonic()
    with (build/(name+'.log')).open('w') as log:
        done = subprocess.run(command, cwd=build, stdout=log, stderr=subprocess.STDOUT, env={**os.environ,'LEAN_PATH':str(build)})
    stdout = (build/(name+'.log')).read_text()
    j = {'residual':i,'source_sha256':hashlib.sha256(text.encode()).hexdigest(), 'pins':len(pins),'hints':len(plans.get(str(i),[])),
         'exit':done.returncode,'seconds':round(time.monotonic()-start,3),'output':stdout,'command':command[1:]}
    (build/(name+'.json')).write_text(json.dumps(j,indent=2)+'\n')
    print(json.dumps(j),flush=True)
    if done.returncode or 'sorryAx' in stdout:
        raise SystemExit(1)
