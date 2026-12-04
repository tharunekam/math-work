#!/usr/bin/env python3
"""Regenerate the separate native-root, ODE-log and finite-Jacobian review."""
import datetime, json, subprocess, sys, time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
base=LANE/'c/ratio2-twist4-review';primary=LANE/'general/ratio2/twist4-certificate'
out=LANE/'root/twist4-independent-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,'REVIEW_SHA256SUMS');inputs=manifest(primary,'MANIFEST.sha256');deps=manifest(primary,'DEPENDENCIES.sha256')
cmd=[sys.executable,str(base/'replay.py'),'--gp',str(GP)]
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=300)
stdout=out/'replay.stdout';stderr=out/'replay.stderr';stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
assert run.stdout==(base/'verification.txt').read_bytes()
assert run.stdout.endswith(b'FULL INTERSECTION EMPTY; mod-three kernel only zero.\n')
assert manifest(base,'REVIEW_SHA256SUMS')==before and manifest(primary,'MANIFEST.sha256')==inputs and manifest(primary,'DEPENDENCIES.sha256')==deps
rec=dict(started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
    command=cmd,returncode=0,stderr_empty=True,source_sha256=before,primary_sha256=inputs,dependency_sha256=deps,
    gp_sha256=sha(GP),stdout_sha256=sha(stdout),byte_identical_to='c/ratio2-twist4-review/verification.txt',
    scope='Independent full source replay excludes rootclass4 for coefficient2 at length5, at all heights. Rootclass7, full coefficient2, and the original conjecture remain open.')
(out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,seconds=rec['seconds'],receipt=str(out/'receipt.json'))))
