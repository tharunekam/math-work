#!/usr/bin/env python3
"""Replay frozen coefficient-twelve arithmetic with its precise partial scope."""
import argparse
import datetime
import json
import subprocess
import time
from replay_ratio2 import LANE, GP, ENV, sha, manifest

ap=argparse.ArgumentParser()
ap.add_argument('mode',choices=['torsion','odd-saturation','jacobian','ramified','centers','dyadic','good','good8','mixed','odd','formal','odd2'])
mode=ap.parse_args().mode
base=LANE/'c/ratio12'
mf='MIXED_SHA256SUMS'
arith='../next-ratio/mw3-complete/arithmetic.gp'
commands={
 'torsion':([str(GP),'-fq','-s','512M','torsion.gp'],'torsion.txt'),
 'odd-saturation':([str(GP),'-fq','-s','512M',arith,'sat_witness_input.gp','oddsat.gp'],'oddsat2.txt'),
 'jacobian':([str(GP),'-fq','-s','512M','../next-ratio/fields.gp','../next-ratio/local.gp','jacobian.gp'],'jacobian.txt'),
 'ramified':([str(GP),'-fq','-s','512M','ramified.gp'],'ramified.txt'),
 'centers':(['python3','centers.py','11'],'centers11.gp'),
 'dyadic':([str(GP),'-fq','-s','512M',arith,'basis32.gp','centers11.gp','coord32.gp'],'local32.txt'),
 'good':([str(GP),'-fq','-s','512M',arith,'finite_good.gp','mixed1008.gp'],'mixed1008.txt'),
 'good8':([str(GP),'-fq','-s','512M',arith,'finite_good.gp','good8.gp'],'good8.txt'),
 'mixed':(['python3','verify_mixed.py'],'verified_mixed6048.jsonl'),
}
if mode in ('odd','formal','odd2'):
    sub,mf,target={'odd':('odd','ODD_SHA256SUMS','review.json'),
                   'formal':('formal3','FORMAL_SHA256SUMS','proof.json'),
                   'odd2':('odd2','ODD2_SHA256SUMS','proof.json')}[mode]
    base=LANE/'search2/ratio12'/sub
    cmd=['python3','verify.py','--gp',str(GP)]
else:cmd,target=commands[mode]
before=manifest(base,mf)
dependencies={}
if (base/'DEPENDENCIES.sha256').exists():
    dependencies=manifest(base,'DEPENDENCIES.sha256')
out=LANE/'root/coefficient12-replay';out.mkdir(parents=True,exist_ok=True)
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=600)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr')
stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
assert run.stdout==(base/target).read_bytes(),mode+' output mismatch'
assert manifest(base,mf)==before
if dependencies:assert manifest(base,'DEPENDENCIES.sha256')==dependencies
rec=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
         seconds=time.monotonic()-tick,command=cmd,returncode=0,stderr_empty=True,
         source_sha256=before,dependency_sha256=dependencies,gp_sha256=sha(GP),
         stdout_sha256=sha(stdout),byte_identical_to=str((base/target).relative_to(LANE)),
         scope='Auxiliary Jacobian and necessary local conditions only. Both coefficient-twelve squareclasses remain locally feasible; neither coefficient twelve nor the original problem is solved.')
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,mode=mode,seconds=rec['seconds'],receipt=str(out/(mode+'.receipt.json')))))
