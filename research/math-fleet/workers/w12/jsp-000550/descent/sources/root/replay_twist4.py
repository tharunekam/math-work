#!/usr/bin/env python3
"""Rebuild the frozen twist-four candidate and compare every certificate row."""
import datetime, json, subprocess, sys, time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
base=LANE/'general/ratio2/twist4-certificate';out=LANE/'root/twist4-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,'MANIFEST.sha256');deps=manifest(base,'DEPENDENCIES.sha256')
cmd=[sys.executable,str(base/'replay.py'),'--gp',str(GP)]
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=240)
stdout=out/'replay.stdout';stderr=out/'replay.stderr';stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
assert run.stdout==(base/'receipt.json').read_bytes()
assert manifest(base,'MANIFEST.sha256')==before and manifest(base,'DEPENDENCIES.sha256')==deps
data=json.loads(run.stdout)
assert data['stages']==[[17,[1728,1728]],[53,[576,576]],[59,[192,192]],[61,[96,96]],[127,[16,32]],[367,[8,32]],[823,[0,8]],[853,[0,0]]]
assert data['good_order_7']==143 and len(data['dyadic_disks'])==128 and data['mod3_kernel']==[[0,0,0,0]]
rec=dict(started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
    command=cmd,returncode=0,stderr_empty=True,source_sha256=before,dependency_sha256=deps,gp_sha256=sha(GP),stdout_sha256=sha(stdout),
    byte_identical_to='general/ratio2/twist4-certificate/receipt.json',stages=data['stages'],
    scope='Execution replay of coefficient2 rootclass4 candidate; mathematical independent review recorded separately. Rootclass7 and the original problem remain open.')
(out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,seconds=rec['seconds'],stages=data['stages'])))
