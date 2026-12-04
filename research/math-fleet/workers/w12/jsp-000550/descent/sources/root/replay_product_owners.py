#!/usr/bin/env python3
"""Reproduce the contact certificates and the exact finite near-collision controls."""
import datetime, json, subprocess, sys, time
from replay_ratio2 import LANE, manifest, sha
base=LANE/'search2/original-product-owners';out=LANE/'root/product-owner-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,'OWNER_SHA256SUMS');deps=manifest(base,'DEPENDENCIES.sha256')
results=[]
for script,expected in [('conic_owner.py','conics.json'),('verify_conic.py','verified.json'),('near_controls.py','near_controls.json')]:
    cmd=[sys.executable,str(base/script)];start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
    run=subprocess.run(cmd,cwd=base,capture_output=True,timeout=60)
    stdout=out/(script+'.stdout');stderr=out/(script+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
    assert run.returncode==0 and not run.stderr,(script,run.returncode,run.stderr.decode())
    assert run.stdout==(base/expected).read_bytes(),script
    results.append(dict(script=script,started_at=start,seconds=time.monotonic()-tick,returncode=0,stderr_empty=True,
        byte_identical_to=str((base/expected).relative_to(LANE)),stdout_sha256=sha(stdout)))
assert manifest(base,'OWNER_SHA256SUMS')==before and manifest(base,'DEPENDENCIES.sha256')==deps
rec=dict(replays=results,source_sha256=before,dependency_sha256=deps,
    scope='Exact contact identities and finite unequal-pair controls. Asymptotic proofs reviewed separately; neither construction is a counterexample or an original solution.')
(out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,replays=results)))
