#!/usr/bin/env python3
"""Replay explicit Kummer and reciprocity tests, with no global insolubility claim."""
import datetime, json, subprocess, sys, time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
base=LANE/'c/ratio12';out=LANE/'root/coefficient12-pairing-replay';out.mkdir(parents=True,exist_ok=True)
mode=sys.argv[1]
manifests=['PAIR_SHA256SUMS','ANCHORLESS_SHA256SUMS','PAIRING_SHA256SUMS']
common=['../next-ratio/fields.gp','pair.gp','torsor_norm.gp','ct_points.gp','ct_saturate.gp','brauer117.gp','eval_brauer.gp','diagonal_brauer.gp']
if mode=='untwisted':
    names=common+['ct_partner.gp','ct_local.gp'];expected=base/'pairing117.txt'
elif mode=='pointed':
    names=common+['partner29/setup.gp','partner29/diagonal.gp','partner29/norm.gp']
    expected=base/'partner29/receipt.txt';manifests.append('partner29/POINTED_SHA256SUMS')
else:raise ValueError(mode)
def snapshot():
    return {name:manifest((base/name).parent,(base/name).name) for name in manifests}
before=snapshot()
cmd=[str(GP),'-fq','-s','512M']+names
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=180)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
assert run.stdout==expected.read_bytes(),mode
assert snapshot()==before
rec=dict(started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
    mode=mode,command=cmd,returncode=0,stderr_empty=True,source_sha256=before,gp_sha256=sha(GP),stdout_sha256=sha(stdout),
    byte_identical_to=str(expected.relative_to(LANE)),scope='Explicit five-dimensional candidate span and four quaternion tests are exhausted. The class117 quartic remains everywhere locally soluble with unknown global solubility.')
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=rec['seconds'])))
