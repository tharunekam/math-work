#!/usr/bin/env python3
"""Replay the scoped coefficient-four rank and local arithmetic; retain its obstruction."""
import datetime
import json
import subprocess
import time
from replay_ratio2 import LANE, GP, ENV, sha, manifest

base=LANE/'c/ratio4';out=LANE/'root/coefficient4-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,'RANK_DYADIC_SHA256SUMS')
commands=[
 ('jacobian',[str(GP),'-fq','-s','512M','../next-ratio/fields.gp','../next-ratio/local.gp','jacobian.gp'],'jacobian.txt'),
 ('ramified',[str(GP),'-fq','-s','512M','ramified.gp'],'ramified.txt'),
 ('centers',['python3','centers.py','9'],'centers9.gp'),
 ('local8',[str(GP),'-fq','-s','512M','../next-ratio/mw3-complete/arithmetic.gp','basisloc.gp','centers9.gp','coord8.gp'],'local8.txt')]
rows=[]
for mode,cmd,target in commands:
    tick=time.monotonic();started=datetime.datetime.now(datetime.timezone.utc).isoformat()
    run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=180)
    stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
    assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
    assert run.stdout==(base/target).read_bytes(),mode+' mismatch'
    rows.append(dict(mode=mode,started_at=started,seconds=time.monotonic()-tick,command=cmd,
                     returncode=0,stderr_empty=True,byte_identical_to=str((base/target).relative_to(LANE)),
                     stdout_sha256=sha(stdout)))
assert manifest(base,'RANK_DYADIC_SHA256SUMS')==before
rec=dict(replays=rows,source_sha256=before,gp_sha256=sha(GP),
         scope='Exact coefficient-four Jacobian rank and local arithmetic, with a surviving inadmissible zero-product point. Coefficient-four and the original problem remain open.')
(out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,replays=len(rows),receipt=str(out/'receipt.json'))))
