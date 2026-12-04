#!/usr/bin/env python3
"""Replay the everywhere-locally-soluble quartic and its nonzero Selmer target."""
import datetime
import json
import subprocess
import time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
base=LANE/'c/ratio12';out=LANE/'root/coefficient12-anchorless-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,'ANCHORLESS_SHA256SUMS')
deps=manifest(base,'PAIR_SHA256SUMS')
cmd=[str(GP),'-fq','-s','512M','../next-ratio/fields.gp','pair.gp','torsor_norm.gp','selmer117.gp']
started=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=180)
stdout=out/'replay.stdout';stderr=out/'replay.stderr';stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
assert run.stdout==(base/'selmer117.txt').read_bytes()
prefix=(base/'torsor_norm.txt').read_bytes();assert run.stdout.startswith(prefix)
assert manifest(base,'ANCHORLESS_SHA256SUMS')==before and manifest(base,'PAIR_SHA256SUMS')==deps
rec=dict(started_at=started,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
         command=cmd,returncode=0,stderr_empty=True,source_sha256=before,dependency_sha256=deps,
         gp_sha256=sha(GP),stdout_sha256=sha(stdout),byte_identical_to='c/ratio12/selmer117.txt',
         prefix_identical_to='c/ratio12/torsor_norm.txt',
         scope='All completions of the degree15 field have points on the class117 quartic; its explicit nonzero 2-Selmer class may or may not come from a global point. No global insolubility, coefficient12 or original solution is claimed.')
(out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(verified=True,seconds=rec['seconds'],receipt=str(out/'receipt.json'))))
