"""Check finite examples using the independently restored official release compiler."""
from datetime import datetime, timezone
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess
import sys

src=Path(__file__).resolve().parent
repo=src.parents[1]
exe=Path(sys.argv[1]).resolve()
env=os.environ.copy()
env['LEAN_PATH']=str(src/'build')
def get_hash(path):
    b=path.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def probe(args):
    return subprocess.run([exe,*args],env=env,text=True,capture_output=True,check=True).stdout.strip()
version=probe(['--version'])
rev=probe(['--githash'])
assert rev=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
stems=['Core','Case130','Case168','Case171','Case217','Case214','Case269','Case272','Case171Degree','Case334','Case404']
if len(sys.argv)>2:stems=sys.argv[2:]
for stem in stems:
    p=src/'src'/'FleetHelpers'/'MarkedExamples'/(stem+'.lean')
    o=src/'build'/'FleetHelpers'/'MarkedExamples'/(stem+'.olean')
    cmd=[str(exe),'-j','1','-R',str(src/'src'),'-o',str(o),str(p)]
    start=datetime.now(timezone.utc).isoformat()
    run=subprocess.run(cmd,env=env,text=True,capture_output=True)
    r=dict(module='FleetHelpers.MarkedExamples.'+stem,source_git_blob=get_hash(p),lean_version=version,
           lean_git=rev,compiler_sha256=sha256(exe.read_bytes()).hexdigest(),command=cmd,LEAN_PATH=env['LEAN_PATH'],
           started_at=start,finished_at=datetime.now(timezone.utc).isoformat(),stdout=run.stdout,stderr=run.stderr,exit_status=run.returncode)
    (src/(stem+'.receipt.json')).write_text(json.dumps(r,indent=2)+'\n')
    print(stem,run.returncode,r['stdout'][:300],r['stderr'][:300],flush=True)
    if run.returncode:sys.exit(run.returncode)
