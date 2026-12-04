#!/usr/bin/env python3
"""Replay frozen twist-seven reduction or coefficient-six mask-forty candidate."""
import datetime, json, subprocess, sys, time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
mode=sys.argv[1]
if mode=='twist7':base=LANE/'general/ratio2/twist7-certificate'
elif mode=='six40':base=LANE/'c/ratio6/mask40'
else:raise ValueError(mode)
out=LANE/'root/next-local-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,'MANIFEST.sha256');deps=manifest(base,'DEPENDENCIES.sha256')
cmd=[sys.executable,str(base/'replay.py'),'--gp',str(GP)]
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=300)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
assert run.stdout==(base/'receipt.json').read_bytes(),mode
assert manifest(base,'MANIFEST.sha256')==before and manifest(base,'DEPENDENCIES.sha256')==deps
data=json.loads(run.stdout)
rec=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
    command=cmd,returncode=0,stderr_empty=True,source_sha256=before,dependency_sha256=deps,gp_sha256=sha(GP),
    stdout_sha256=sha(stdout),byte_identical_to=str((base/'receipt.json').relative_to(LANE)),
    scope='Actual execution replay only; separate mathematical reviews establish coverage. Neither original coefficient2 nor coefficient6 is complete.')
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=rec['seconds'])))
