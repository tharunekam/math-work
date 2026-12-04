#!/usr/bin/env python3
"""Replay exact Fisher global data; no local pairing conclusion is inferred."""
import datetime,json,subprocess,sys,time
from replay_ratio2 import LANE,GP,ENV,sha

mode=sys.argv[1];base=LANE/'general/ratio2/matching-pairing/verified';manifest_name='FISHER_GLOBAL_SHA256SUMS'
out=LANE/'root/checkpoint14-replay';out.mkdir(parents=True,exist_ok=True)
def sources():
 found={};seen=set()
 def visit(p):
  p=p.resolve()
  if p in seen:return
  seen.add(p);found[str(p.relative_to(LANE))]=sha(p)
  for line in p.read_text().splitlines():
   h,n=line.split(maxsplit=1);q=(p.parent/n).resolve()
   assert q.is_relative_to(LANE) and sha(q)==h,(p,n)
   found[str(q.relative_to(LANE))]=h
   if q.name.endswith(('SHA256SUMS','.sha256')):visit(q)
 visit(base/manifest_name);return found
if mode=='two-class8404992':
 cmd=[sys.executable,'verify.py','--gp',str(GP),'--mask','8404992'];target='cover8404992.json'
elif mode=='two-fisher-global':
 cmd=[sys.executable,'fisher_global.py','--gp',str(GP)];target='fisher_global.json'
elif mode=='jacobi-independent':
 base=LANE/'search2/jacobi-sign-review';manifest_name='JACOBI_SHA256SUMS'
 cmd=[sys.executable,'verify.py'];target='verified.json'
elif mode=='projected-lcms':
 base=LANE/'search2/original-projected-lcms';manifest_name='PROJECTED_SHA256SUMS'
 cmd=[sys.executable,'verify.py'];target='verified.json'
elif mode=='six-second-reduction':
 base=LANE/'c/ratio6/ct-conics';manifest_name='SECOND_REDUCTION_SHA256SUMS'
 cmd=[str(GP),'-fq','-s','768M','../../next-ratio/fields.gp','../pair.gp',
  '../mask3/anchor_basis.gp','../mask3/mask3sel.gp','../extra-symbols/sources.gp',
  'first.gp','second_reduction.gp','finite_support.gp'];target='second_reduction_receipt.txt'
elif mode=='six-pairing-control':
 base=LANE/'c/ratio6/ct-conics';manifest_name='PAIRING_CONTROL_SHA256SUMS'
 cmd=[str(GP),'-fq','-s','768M','../../next-ratio/fields.gp','../pair.gp',
  '../mask3/anchor_basis.gp','../mask3/mask3sel.gp','../extra-symbols/sources.gp',
  'first.gp','second_reduction.gp','finite_support.gp','pairing_control.gp'];target='pairing_control_receipt.txt'
else:raise ValueError(mode)
before=sources();start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
r=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=600)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(r.stdout);stderr.write_bytes(r.stderr)
assert r.returncode==0 and not r.stderr,(r.returncode,r.stderr.decode())
assert r.stdout==(base/target).read_bytes(),mode
assert sources()==before
receipt=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 seconds=time.monotonic()-tick,command=cmd,returncode=0,stderr_empty=True,
 source_sha256=before,gp_sha256=sha(GP) if mode.startswith(('two-','six-')) else None,stdout_sha256=sha(stdout),stderr_sha256=sha(stderr),
 byte_identical_to=str((base/target).relative_to(LANE)),
 scope=('Exact first-quartic known-zero pairing control, returning sign +1. The intended pairing with h40, full rank upper bound and original-problem completion remain unresolved.' if mode=='six-pairing-control' else 'Exact original conic/quartic, Fisher global identities, sign controls or projected-LCM controls in their written scope. No local pairing value, full rank upper bound or original-problem completion.'))
(out/(mode+'.receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=receipt['seconds'])))
