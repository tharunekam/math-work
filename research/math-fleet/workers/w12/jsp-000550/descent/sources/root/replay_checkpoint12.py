#!/usr/bin/env python3
"""Run frozen structural certificates without interpreting them as solutions."""
import datetime,json,subprocess,sys,time
from replay_ratio2 import LANE,GP,ENV,sha,manifest
mode=sys.argv[1];out=LANE/'root/checkpoint12-replay';out.mkdir(parents=True,exist_ok=True)
if mode=='six-mask3':
 base=LANE/'c/ratio6/mask3';mf='MANIFEST.sha256';expected='receipt.txt'
 cmd=[str(GP),'-fq','-s','512M','../../next-ratio/fields.gp','../../next-ratio/local.gp','../pair.gp','anchor_basis.gp','mask3sel.gp','branch_subfields.gp','root7.gp','diagonal.gp']
elif mode=='six-transfer':
 base=LANE/'c/ratio6/mask3';mf='TRANSFER_SHA256SUMS';expected='transfer7.txt'
 cmd=[str(GP),'-fq','-s','512M','../../next-ratio/fields.gp','../pair.gp','anchor_basis.gp','mask3sel.gp','transfer7.gp']
elif mode in ('center-parity','polynomial'):
 base=LANE/('search2/original-center-parity' if mode=='center-parity' else 'search2/original-polynomial-range')
 mf='CENTER_SHA256SUMS' if mode=='center-parity' else 'POLYNOMIAL_SHA256SUMS';expected='verified.json'
 cmd=[sys.executable,'verify.py']
elif mode.startswith('prym-'):
 base=LANE/'general/ratio2/prym-work';mf='PRYM_SHA256SUMS'
 if mode=='prym-orders':expected='orders.txt';cmd=[str(GP),'-q','-s','500M','orders.gp']
 else:
  p=int(mode.split('-')[1]);assert p in (7,11);expected='tangent'+str(p)+'.json';cmd=[sys.executable,'plane.py',str(p)]
else:raise ValueError(mode)
before=manifest(base,mf);start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=600)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
assert run.stdout==(base/expected).read_bytes(),mode
assert manifest(base,mf)==before
rec=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
 command=cmd,returncode=0,stderr_empty=True,source_sha256=before,gp_sha256=sha(GP) if 'gp' in cmd[0] else None,
 stdout_sha256=sha(stdout),byte_identical_to=str((base/expected).relative_to(LANE)),
 scope='Actual frozen structural replay; no complete original or coefficient-case solution is implied.')
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=rec['seconds'])))
