#!/usr/bin/env python3
"""Run the separate finite-field implementations and known-overlap control."""
import argparse
import datetime
import json
import re
import shutil
import subprocess
import time
from replay_ratio2 import LANE, GP, ENV, sha, manifest

ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['degree-one','field-export','high-fields','overlap']);mode=ap.parse_args().mode
base=LANE/'general/ratio2/true-local';root=LANE/'general'
before=manifest(base,'FINITE_REVIEW_MANIFEST.sha256')
matching=manifest(base.parent/'matching-descent','MATCHING_MANIFEST.sha256')
out=LANE/'root/matching-independent-replay';out.mkdir(parents=True,exist_ok=True)
prefix=['ratio2/classes.gp','ratio2/pair.gp','ratio2/shared45.gp','ratio2/outer_fields.gp','ratio2/matching-descent/global.gp']
cwd=root
if mode=='degree-one':
    cmd=[str(GP),'-fq','-s','750M','ratio2/true-local/replay_inputs.gp','ratio2/true-local/finite_replay.gp'];target='finite_replay.txt'
elif mode=='field-export':
    cmd=[str(GP),'-fq','-s','750M']+prefix+['ratio2/matching-descent/good_dirs.gp','ratio2/true-local/field_tables.gp'];target='field_tables.txt'
elif mode=='overlap':
    cmd=[str(GP),'-fq','-s','750M']+prefix+['../c/ratio2-controls/known_controls.gp','../c/ratio2-controls/elliptic_controls.gp','ratio2/field36-work/halves.gp','ratio2/true-local/overlap.gp'];target='overlap_verified.txt'
else:
    # Run the independent implementation in a separate input copy.
    stage=out/'high-source';stage.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(base/'high_replay.py',stage/'high_replay.py')
    shutil.copyfile(base/'field_tables.txt',stage/'field_tables.txt')
    shared=stage.parent/'matching-descent';shared.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(base.parent/'matching-descent/high.txt',shared/'high.txt')
    cmd=['python3',str(stage/'high_replay.py')];cwd=stage;target=None
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=cwd,env=ENV,capture_output=True,timeout=360)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
normalization=None
if target:
    def norm(raw):
        lines=raw.splitlines(keepends=True)
        stamps=[v for v in lines if re.fullmatch(rb'Start relative discriminant [0-9]+\n',v)]
        assert len(stamps)==(0 if mode=='degree-one' else 1)
        return b''.join(v for v in lines if v not in stamps)
    assert norm(run.stdout)==norm((base/target).read_bytes()),mode+' transcript mismatch'
    if mode!='degree-one':normalization='Unique getwalltime metadata line only'
else:assert run.stdout==(base/'high_replay.json').read_bytes()
assert manifest(base,'FINITE_REVIEW_MANIFEST.sha256')==before
assert manifest(base.parent/'matching-descent','MATCHING_MANIFEST.sha256')==matching
rec=dict(mode=mode,started_at=start,seconds=time.monotonic()-tick,command=cmd,returncode=0,stderr_empty=True,
         source_sha256=before,matching_source_sha256=matching,gp_sha256=sha(GP),stdout_sha256=sha(stdout),
         mathematical_transcript_byte_identical=True,omitted_metadata=normalization,
         compared_with=str((base/(target or 'high_replay.json')).relative_to(LANE)),
         scope='Independent finite-field replay and actual known overlap control; 8 and 48 covering classes remain, with no full rational-point classification.')
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,mode=mode,seconds=rec['seconds'],receipt=str(out/(mode+'.receipt.json')))))
