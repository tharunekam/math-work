#!/usr/bin/env python3
"""Replay the independent coefficient-twelve rank and original-LCM local certificates."""
import argparse
import datetime
import json
import itertools
import subprocess
import time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['rank','lcm','ternary','four-local3']);mode=ap.parse_args().mode
if mode=='four-local3':
    base=LANE/'search2/ratio4-local3';mf='LOCAL_SHA256SUMS';script='verify.py';target='verify.json'
else:
    base=LANE/'search2/ratio12';mf='DESCENT_SHA256SUMS'
    script={'rank':'verify.py','lcm':'lcm.py','ternary':'ternary.py'}[mode]
    target={'rank':'proof.json','lcm':'lcm.json','ternary':'ternary.json'}[mode]
before=manifest(base,mf);out=LANE/'root/rank12-replay';out.mkdir(parents=True,exist_ok=True)
extra={}
if mode=='four-local3':
    producer=LANE/'c/ratio4'
    manifest(producer,'RANK_DYADIC_SHA256SUMS')
    lines=(producer/'local8.txt').read_text().splitlines()
    gens=[json.loads(s[5:])[1] for s in lines if s.startswith('GEN8 ')]
    targets={tuple(w%4 for w in v) for v in json.loads(next(s[7:] for s in lines if s.startswith('CURVE8 ')))[2]}
    def fake(v):
        a=0
        for n,w in zip(v,(12,110,104,99,0)):
            if n%2:a^=w
        return a
    candidates={v for v in itertools.product(range(4),repeat=5) if fake(v) in (13,99,104)}
    admitted={v for v in candidates if tuple(sum(v[i]*gens[i][j] for i in range(5))%4 for j in range(2)) in targets}
    old={tuple(json.loads(s[9:])) for s in (producer/'dyadic.txt').read_text().splitlines() if s.startswith('SURVIVOR ')}
    assert len(candidates)==192 and len(admitted)==96 and admitted==old
    extra=dict(dyadic_projection_rederived_from_frozen_mod8=True,
               frozen_mod8_sha256=sha(producer/'local8.txt'),legacy_dyadic_sha256=sha(producer/'dyadic.txt'),
               full_candidates_mod4=192,dyadic_survivors_mod4=96)
cmd=['python3',str(base/script)]+([] if mode=='ternary' else ['--gp',str(GP)])
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=180)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
assert run.stdout==(base/target).read_bytes(),mode+' output mismatch'
assert manifest(base,mf)==before
rec=dict(mode=mode,started_at=start,seconds=time.monotonic()-tick,command=cmd,returncode=0,stderr_empty=True,
         source_sha256=before,gp_sha256=sha(GP),stdout_sha256=sha(stdout),byte_identical_to=str((base/target).relative_to(LANE)),
         scope='Certified auxiliary rank and necessary local constraints only; coefficient-twelve, coefficient-four and original problem remain open')
rec.update(extra)
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,mode=mode,seconds=rec['seconds'],receipt=str(out/(mode+'.receipt.json')))))
