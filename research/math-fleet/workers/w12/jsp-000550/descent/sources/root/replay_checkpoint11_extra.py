#!/usr/bin/env python3
"""Execute frozen independent/local and integer controls, preserving actual receipts."""
import datetime, json, subprocess, sys, time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
mode=sys.argv[1]
if mode=='six40-independent':
    base=LANE/'general/review6'; mf='MANIFEST.sha256'; expected='receipt.json'
    cmd=[sys.executable,str(base/'review.py'),str(GP)]
elif mode=='gap-powers':
    base=LANE/'search2/original-gap-powers';mf='GAP_POWER_SHA256SUMS';expected='gap_powers_verified.json'
    cmd=[sys.executable,str(base/'verify_gap_powers.py')]
elif mode=='infinity-witnesses':
    base=LANE/'general/ratio2/twist7-certificate';mf='MANIFEST.sha256';expected='infinity_translation.txt'
    cmd=[sys.executable,str(base/'infinity_translation.py')]
elif mode=='twist7-independent':
    base=LANE/'c/ratio6/twist7-review';mf='REVIEW_SHA256SUMS';expected='review.json'
    cmd=[sys.executable,str(base/'review.py'),'--gp',str(GP)]
else: raise ValueError(mode)
out=LANE/'root/checkpoint11-extra-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,mf);start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=300)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
assert run.stdout==(base/expected).read_bytes(),mode
assert manifest(base,mf)==before
rec=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
    command=cmd,returncode=0,stderr_empty=True,source_sha256=before,gp_sha256=sha(GP) if mode in ('six40-independent','twist7-independent') else None,
    stdout_sha256=sha(stdout),byte_identical_to=str((base/expected).relative_to(LANE)),
    scope='Actual execution replay. Mathematical coverage is reviewed separately. Original remains unsolved.')
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=rec['seconds'])))
