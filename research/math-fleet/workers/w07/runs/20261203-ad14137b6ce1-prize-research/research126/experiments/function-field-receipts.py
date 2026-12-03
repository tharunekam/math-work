"""Capture deterministic results plus original source hash, command, exit and times."""
import hashlib,json,os,shlex,subprocess,sys,time
from datetime import datetime,timezone
from pathlib import Path
root=Path(__file__).resolve().parent
jobs=[('three',[]),('three-algebraic',['--ignore-signs']),('quadratic-one',['--quadratic=1,0']),('quadratic-minus-two',['--quadratic=-2,0']),('quadratic-cyclotomic',['--quadratic=1,1']),('quadratic-golden',['--quadratic=-1,1']),('quadratic-two',['--quadratic=2,1']),('quadratic-three',['--quadratic=3,1']),('quadratic-three-one',['--quadratic=1,3']),('quadratic-four-one',['--quadratic=1,4'])]
source='function-field-three.py';digest=lambda b:hashlib.sha256(b).hexdigest()
for label,flags in jobs:
    cmd=[sys.executable,'-B',source,*flags];beg=datetime.now(timezone.utc);start=time.monotonic()
    run=subprocess.run(cmd,cwd=root,capture_output=True,check=False)
    receipt=dict(command=shlex.join(cmd),cwd=str(root),sourceSha256=digest((root/source).read_bytes()),startUTC=beg.isoformat(),endUTC=datetime.now(timezone.utc).isoformat(),elapsedSeconds=round(time.monotonic()-start,5),exitCode=run.returncode,stdoutSha256=digest(run.stdout))
    if run.returncode:raise RuntimeError((receipt,run.stderr.decode()))
    if label in ('three','three-algebraic','quadratic-one'):(root/f'function-field-{label}.json').write_bytes(run.stdout)
    print(json.dumps(dict(receipt=receipt,result=json.loads(run.stdout))),flush=True)
