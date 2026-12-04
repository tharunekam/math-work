#!/usr/bin/env python3
"""Replay the producer's exhaustive dyadic calculation without changing its sources."""
import datetime
import hashlib
import json
import subprocess
import time
from pathlib import Path
from replay_ratio2 import LANE, GP, ENV, sha

base=LANE/'c/next-ratio/mw3-complete'
out=LANE/'root/coefficient3-full-replay'
out.mkdir(parents=True,exist_ok=True)
files=['centers.py','arithmetic.gp','formal.gp','exhaust.gp','centers14.gp','exhaust.txt']
before={n:sha(base/n) for n in files}
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
centers=subprocess.run(['python3',str(base/'centers.py'),'14'],capture_output=True,timeout=90)
assert centers.returncode==0 and not centers.stderr
assert centers.stdout==(base/'centers14.gp').read_bytes()
generated=out/'centers14.gp';generated.write_bytes(centers.stdout)
cmd=[str(GP),'-fq','-s','512M',str(base/'arithmetic.gp'),str(base/'formal.gp'),str(generated),str(base/'exhaust.gp')]
run=subprocess.run(cmd,capture_output=True,env=ENV,cwd=base,timeout=600)
(out/'exhaust.stdout').write_bytes(run.stdout);(out/'exhaust.stderr').write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
assert run.stdout==(base/'exhaust.txt').read_bytes(),'producer transcript mismatch'
assert b'EXHAUST [6236, 6236, 49888, 0]' in run.stdout
assert before=={n:sha(base/n) for n in files}
rec=dict(started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
         seconds=time.monotonic()-tick,command=cmd,returncode=run.returncode,stderr_empty=True,
         centers_generator_exit_code=centers.returncode,all_centers_regenerated=True,
         byte_identical_to=str((base/'exhaust.txt').relative_to(LANE)),source_sha256=before,
         gp_sha256=sha(GP),stdout_sha256=sha(out/'exhaust.stdout'),
         cells=6236,class_cell_pairs=49888,surviving_intersections=0,
         scope='Actual exhaustive arithmetic replay; mathematical coverage and geometric hypotheses reviewed separately; original all-length problem not solved')
(out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,seconds=rec['seconds'],receipt=str(out/'receipt.json'))))
