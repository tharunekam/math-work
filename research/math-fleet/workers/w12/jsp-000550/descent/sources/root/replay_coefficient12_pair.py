#!/usr/bin/env python3
"""Replay the class-29 saturation certificate, retaining its missing global rank."""
import datetime
import json
import subprocess
import time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
base=LANE/'c/ratio12';out=LANE/'root/coefficient12-pair-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,'PAIR_SHA256SUMS')
rows=[]
gp=[str(GP),'-fq','-s','512M','../next-ratio/fields.gp']
jobs=[('root-classes',gp+['root_controls.gp'],'root_controls.txt'),
      ('anchors',gp+['pair.gp','anchors117.gp','ellprimes.gp'],'anchors117.txt'),
      ('jets',gp+['pair.gp','elliptic29.gp','prime337.gp','jets29.gp'],'jets337.txt'),
      ('intersection',['python3','../ratio2-controls/finite_directions.py',str(out/'jets.stdout')],'intersection337.json'),
      ('bind',['python3','bind29.py',str(out/'jets.stdout'),str(out/'intersection.stdout')],'bind29.txt')]
for mode,cmd,target in jobs:
    start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
    run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=360)
    stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
    assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
    assert run.stdout==(base/target).read_bytes(),mode+' output mismatch'
    rows.append(dict(mode=mode,started_at=start,seconds=time.monotonic()-tick,command=cmd,
                     returncode=0,stderr_empty=True,stdout_sha256=sha(stdout),
                     byte_identical_to=str((base/target).relative_to(LANE))))
assert manifest(base,'PAIR_SHA256SUMS')==before
rec=dict(source_sha256=before,gp_sha256=sha(GP),replays=rows,
         scope='Class29 known rank-two saturation only. Full elliptic rank upper bound is missing. Class117 is not classified. Bounded sparse anchor search is included as producer discovery data and was not rerun here. No coefficient12 or original solution.')
(out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,replays=len(rows),receipt=str(out/'receipt.json'))))
