"""Elaborate and independently replay the terminal divisor and scale bound."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import time

folder = Path(__file__).resolve().parent
module = 'ResidualSixTerminal4d7f'
env = dict(os.environ, LEAN_PATH='.', LEAN_NUM_THREADS='1')
def run(argv):
    begin = datetime.datetime.now(datetime.timezone.utc)
    clock = time.monotonic()
    run = subprocess.run(argv, cwd=folder, env=env, text=True, capture_output=True)
    result = dict(argv=argv, started_utc=begin.isoformat(), seconds=round(time.monotonic()-clock,3),
                  exit_code=run.returncode, stdout=run.stdout, stderr=run.stderr)
    if run.returncode:
        raise RuntimeError(result)
    return result
compiler = run(['lean','-j1','-DwarningAsError=true','-o',module+'.olean',module+'.lean'])
kernel = run(['leanchecker',module])
files = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in
         (folder/(module+'.lean'),folder/(module+'.olean'))}
doc = dict(session='sess-20261209-0445-4d7f',module=module,lean_version=run(['lean','--version'])['stdout'].strip(),
           environment={'LEAN_PATH':'.','LEAN_NUM_THREADS':'1'},files=files,compiler=compiler,kernel=kernel)
(folder/'terminal-receipt.json').write_text(json.dumps(doc,indent=2)+'\n')
print(compiler['seconds'],kernel['seconds'],compiler['stdout'])
