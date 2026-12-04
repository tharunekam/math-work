#!/usr/bin/env python3
import datetime
import json
import subprocess
import time
from replay_ratio2 import LANE, OUT, GP, ENV, sha
src=LANE/'root/ratio2-outer-sclass.gp'
before=sha(src)
OUT.mkdir(parents=True,exist_ok=True)
tick=time.monotonic()
start=datetime.datetime.now(datetime.timezone.utc).isoformat()
run=subprocess.run([str(GP),'-fq','-s','512M',str(src)],env=ENV,capture_output=True,timeout=60)
out=OUT/'outer-sclass.stdout';err=OUT/'outer-sclass.stderr'
out.write_bytes(run.stdout);err.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
assert run.stdout.decode().splitlines()[-1]=='OUTER S CLASS ODD CERTIFIED 9'
assert sha(src)==before
receipt=dict(started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    seconds=time.monotonic()-tick,returncode=run.returncode,stderr_empty=True,
    gp_sha256=sha(GP),source_sha256=before,stdout_sha256=sha(out),
    class_quotient_certified=True,exact_S_prime_HNF_relations=9,S_class_odd_certified=True,
    full_unit_group_certified=False)
target=OUT/'outer-sclass.receipt.json';target.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(dict(verified=True,seconds=receipt['seconds'],receipt=str(target))))
