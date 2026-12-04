#!/usr/bin/env python3
"""Root replay of the projected descent, saturated points and coefficient-three Jacobian."""
import argparse
import datetime
import json
import shutil
import subprocess
import time
from replay_ratio2 import LANE, GP, ENV, sha, manifest

ap=argparse.ArgumentParser()
ap.add_argument('mode',choices=['projector','saturation','jacobian3','building2','local3','pair3','cells3','chords3','dyadic3','geometry3'])
mode=ap.parse_args().mode
if mode in ('dyadic3','geometry3'):
    base=LANE/'search2/ratio3-dyadic-review';name='REVIEW_SHA256SUMS'
    stem='verify' if mode=='dyadic3' else 'geometry';script=stem+'.py';target=stem+'.json'
elif mode in ('pair3','cells3','chords3'):
    base=LANE/'search2/ratio3-cover-review';name='REVIEW_SHA256SUMS'
    stem={'pair3':'pair_characters','cells3':'lcm_cells','chords3':'chords433'}[mode]
    script=stem+'.py';target=stem+'.json'
elif mode=='building2':
    base=LANE/'search2/ratio2-building-review';name='REVIEW_SHA256SUMS';script='verify.py';target='verify.json'
elif mode=='local3':
    base=LANE/'search2/ratio3-local3-review';name='REVIEW_SHA256SUMS';script='verify.py';target='verify.json'
elif mode=='jacobian3':
    base=LANE/'search2/ratio3';name='DESCENT_SHA256SUMS';script='verify.py';target='proof.json'
elif mode=='saturation':
    base=LANE/'general/ratio2/field36-work';name='SATURATION_MANIFEST.sha256';script='saturation_verify.py';target='saturation.json'
else:
    base=LANE/'general/ratio2/field36-work';name='PROJECTOR_MANIFEST.sha256';script='character.py';target='character.json'
before=manifest(base,name)
outdir=LANE/'root/checkpoint7-replay';outdir.mkdir(parents=True,exist_ok=True)
cmd=['python3',str(base/script)]
generated=None
if mode=='projector':
    # This producer writes its JSON beside its script; run an isolated copy.
    stage=outdir/'projector-source'/'field36-work';stage.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(base/script,stage/script)
    shutil.copyfile(base.parent/'norm_relations.py',stage.parent/'norm_relations.py')
    cmd=['python3',str(stage/script)]
    generated=stage/target
if mode in ('jacobian3','cells3','chords3','dyadic3'):cmd+=['--gp',str(GP)]
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=120)
stdout=outdir/(mode+'.stdout');stderr=outdir/(mode+'.stderr')
stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
if generated is None:
    assert run.stdout==(base/target).read_bytes(),mode+' transcript mismatch'
else:
    assert generated.read_bytes()==(base/target).read_bytes(),mode+' generated certificate mismatch'
    assert run.stdout.decode().startswith('RECIPROCAL ')
assert manifest(base,name)==before
rec=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    seconds=time.monotonic()-tick,command=cmd,returncode=run.returncode,stderr_empty=True,
    byte_identical_to=str((base/target).relative_to(LANE)),source_sha256=before,gp_sha256=sha(GP),
    stdout_sha256=sha(stdout),stderr_sha256=sha(stderr),
    scope='Exact stated auxiliary result only; neither full coefficient2 nor full coefficient3 nor original problem solved')
if generated is not None:
    rec.update(generated_certificate_sha256=sha(generated),producer_run_in_isolated_copy=True)
if mode=='dyadic3':
    rec['scope']='Independent arithmetic certificate for the full coefficient-three exclusion, with global descent and geometric coverage established in the separately reviewed proof packets; original all-length problem not solved'
receipt=outdir/(mode+'.receipt.json');receipt.write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=rec['seconds'],receipt=str(receipt))))
