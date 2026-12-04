#!/usr/bin/env python3
"""Replay frozen matching-field restrictions, keeping the remaining covers explicit."""
import argparse
import datetime
import json
import re
import shutil
import subprocess
import time
from replay_ratio2 import LANE, GP, ENV, sha, manifest

ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['global','finite','real','outer','orient','good','high','combine','sieve','geometry']);mode=ap.parse_args().mode
base=LANE/'general/ratio2/matching-descent';root=LANE/'general'
before=manifest(base,'MATCHING_MANIFEST.sha256')
out=LANE/'root/matching-replay';out.mkdir(parents=True,exist_ok=True)
prefix=['ratio2/classes.gp','ratio2/pair.gp','ratio2/shared45.gp','ratio2/outer_fields.gp','ratio2/matching-descent/global.gp']
extra={'global':[],'finite':['odd_witnesses.gp','dyadic_witnesses.gp','replay.gp'],
       'real':['real.gp'],'outer':['outer_transfer.gp'],
       'orient':['outer_transfer.gp','combined.gp','orient.gp'],'good':['good.gp'],
       'high':['good_dirs.gp','high.gp']}
target={'global':'global.txt','finite':'replay.txt','real':'real.txt','outer':'outer_transfer.txt',
        'orient':'orient.txt','good':'good.txt','high':'high.txt'}.get(mode)
generated=[]
if mode in extra:
    cmd=[str(GP),'-fq','-s','750M']+prefix+['ratio2/matching-descent/'+n for n in extra[mode]]
    cwd=root
else:
    stage=out/(mode+'-source');stage.mkdir(parents=True,exist_ok=True);cwd=stage
    if mode=='geometry':
        shutil.copyfile(base.parent/'field36-work/outer_degree_test.py',stage/'outer_degree_test.py')
        shutil.copyfile(base.parent/'field36-work/geometric_halves.json',stage/'geometric_halves.json')
        cmd=['python3',str(stage/'outer_degree_test.py')]
    else:
        script='combine.py' if mode=='combine' else 'good_sieve.py'
        names=['replay.txt','real.txt','outer_transfer.txt'] if mode=='combine' else ['combined.json','good.txt','high.txt']
        for n in names+[script]:shutil.copyfile(base/n,stage/n)
        cmd=['python3',str(stage/script)]
        generated=['combined.json','combined.gp'] if mode=='combine' else ['good_sieve.json']
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=cwd,env=ENV,capture_output=True,timeout=360)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
if target:
    # shared45.gp prints getwalltime(); it is metadata, not a discriminant value.
    def mathematical_transcript(raw):
        lines=raw.splitlines(keepends=True)
        stamps=[v for v in lines if re.fullmatch(rb'Start relative discriminant [0-9]+\n',v)]
        assert len(stamps)==1,'expected exactly one wall-clock metadata line'
        return b''.join(v for v in lines if v not in stamps)
    assert mathematical_transcript(run.stdout)==mathematical_transcript((base/target).read_bytes()),mode+' mathematical transcript mismatch'
elif mode=='geometry':assert run.stdout.decode().strip()=='outerdegree-rank 0 image rank 9 also Lnorm 0'
else:
    for n in generated:assert (stage/n).read_bytes()==(base/n).read_bytes(),mode+' generated certificate mismatch: '+n
assert manifest(base,'MATCHING_MANIFEST.sha256')==before
rec=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
         seconds=time.monotonic()-tick,command=cmd,returncode=0,stderr_empty=True,
         source_sha256=before,gp_sha256=sha(GP),stdout_sha256=sha(stdout),
         compared_with=str((base/target).relative_to(LANE)) if target else generated,
         scope='Exact stated finite-cover restriction only; remaining covers not classified; no coefficient-two or original-problem completion')
if target:
    rec['comparison_omits_only']='The unique Start relative discriminant <getwalltime()> metadata line'
    rec['mathematical_transcript_byte_identical']=True
    rec['raw_transcript_byte_identical']=run.stdout==(base/target).read_bytes()
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,mode=mode,seconds=rec['seconds'],receipt=str(out/(mode+'.receipt.json')))))
