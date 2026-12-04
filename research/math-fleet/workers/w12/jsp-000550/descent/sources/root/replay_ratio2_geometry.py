#!/usr/bin/env python3
"""Arithmetic replay of the producer's frozen geometric model, in an isolated copy."""
import datetime
import json
import shutil
import subprocess
import time
from replay_ratio2 import LANE, ENV, sha, manifest

base=LANE/'general/ratio2/field36-work'
name='TRUE_DIRECTIONS_MANIFEST.sha256'
before=manifest(base,name)
out=LANE/'root/checkpoint7-replay/geometry2'
stage=out/'source';stage.mkdir(parents=True,exist_ok=True)
for line in (base/name).read_text().splitlines():
    _,rel=line.split(maxsplit=1)
    target=stage/rel;target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(base/rel,target)
rows=[]
for stem in ('building','geometric_halves','nine_module','halves_smith'):
    started=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
    run=subprocess.run(['python3',str(stage/(stem+'.py'))],cwd=stage,env=ENV,capture_output=True,timeout=120)
    stdout=out/(stem+'.stdout');stderr=out/(stem+'.stderr')
    stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
    assert run.returncode==0 and not run.stderr,(stem,run.returncode,run.stderr.decode())
    target=stage/(stem+'.json')
    assert target.read_bytes()==(base/(stem+'.json')).read_bytes(),stem
    rows.append(dict(script=stem+'.py',started_at=started,seconds=time.monotonic()-tick,
                     returncode=0,stderr_empty=True,generated_sha256=sha(target),
                     byte_identical_to=str((base/(stem+'.json')).relative_to(LANE))))
assert manifest(base,name)==before
rec=dict(replays=rows,source_sha256=before,
         scope='Exact finite topological and lattice calculations replayed. The producer geometric interpretation is retained as research; no full ratio-two theorem or elliptic rank bound follows.')
(out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,receipts=len(rows),receipt=str(out/'receipt.json'))))
