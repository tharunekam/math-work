#!/usr/bin/env python3
"""Independent replay of newly frozen, scoped continuation packets."""
import datetime,json,subprocess,sys,time
from replay_ratio2 import LANE,GP,ENV,sha

mode=sys.argv[1]
if mode=='two-compact-models':
 base=LANE/'general/ratio2/matching-points'
 manifests=[base/'SMALL_MODELS_SHA256SUMS',base.parent/'matching-pairing/verified/FISHER_GLOBAL_SHA256SUMS',base.parent/'matching-pairing/fisher-local/FISHER_LOCAL_SHA256SUMS']
 cmd=[sys.executable,'verify_models.py','--gp',str(GP)];target=base/'model_replay.json'
 scope='Exact invertible coordinate maps for three known matching quartics. No new global point or rank bound.'
elif mode=='k5-projected-lines':
 base=LANE/'search2/k5-projected-lines';manifests=[base/'LINES_SHA256SUMS']
 cmd=[sys.executable,'verify.py'];target=base/'verified.json'
 scope='Exact jet, resultant, height and finite graph controls for the written projected-prime theorem. This gives no original LCM contradiction.'
elif mode=='two-search-curve':
 base=LANE/'general/ratio2/matching-points'
 manifests=[base/'SEARCH_CURVE_SHA256SUMS',base.parent/'matching-pairing/verified/FISHER_GLOBAL_SHA256SUMS']
 cmd=[sys.executable,'verify_search_curve.py','--gp',str(GP)];target=base/'search_curve_replay.json'
 scope='Exact compact elliptic curve and three rediscovered known-subgroup point relations. These are search controls, not new independent points or a rank upper bound.'
elif mode=='six-oriented-norm':
 base=LANE/'c/ratio6/ct-conics/oriented';manifests=[base/'ORIENTED_SHA256SUMS']
 cmd=[str(GP),'-fq','-s','410M','reciprocal_factors.gp'];target=base/'reciprocal_receipt.txt'
 scope='Two exact norm reductions and a fourteen-factor reciprocal decomposition with locally soluble conics. Explicit reciprocal witnesses, original coordinates and the intended pairing are not supplied.'
elif mode=='six-direct-pair':
 base=LANE/'c/ratio6/ct-conics';manifests=[base/'direct-pair/DIRECT_SHA256SUMS']
 cmd=[str(GP),'-fq','-s','768M','../../next-ratio/fields.gp','../pair.gp','../mask3/anchor_basis.gp','../mask3/mask3sel.gp','../extra-symbols/sources.gp','first.gp','second_reduction.gp','direct-pair/verify.gp'];target=base/'direct-pair/receipt.txt'
 scope='Both homogeneous forms, nonzero coordinate determinant, and quartic invariants checked for the intended direct pairing. No return bit inferred.'
elif mode=='two-integral-models':
 base=LANE/'general/ratio2/matching-points';manifests=[base/'INTEGRAL_QUARTICS_SHA256SUMS',base/'SMALL_MODELS_SHA256SUMS']
 cmd=[sys.executable,'verify_integral_quartics.py','--gp',str(GP)];target=base/'integral_quartic_replay.json'
 scope='All fifteen coefficients, square rescalings and integral basis heights checked. No new point is certified.'
else:raise ValueError(mode)
def source_hashes():
 out={};seen=set()
 def visit(p):
  p=p.resolve()
  if p in seen:return
  seen.add(p);out[str(p.relative_to(LANE))]=sha(p)
  for line in p.read_text().splitlines():
   h,n=line.split(maxsplit=1);q=(p.parent/n).resolve()
   assert q.is_relative_to(LANE) and sha(q)==h,(p,n)
   out[str(q.relative_to(LANE))]=h
   if q.name.endswith(('SHA256SUMS','.sha256')):visit(q)
 for p in manifests:visit(p)
 if mode=='two-search-curve':
  for p in [base.parent/'field36-work/halves.txt',base.parent/'true-local/controls.txt']:
   out[str(p.relative_to(LANE))]=sha(p)
 return out
out=LANE/'root/checkpoint15-replay';out.mkdir(parents=True,exist_ok=True)
before=source_hashes();start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
r=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=600)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(r.stdout);stderr.write_bytes(r.stderr)
assert r.returncode==0 and not r.stderr,(r.returncode,r.stderr.decode())
assert r.stdout==target.read_bytes(),mode
assert source_hashes()==before
receipt=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
 seconds=time.monotonic()-tick,command=cmd,returncode=0,stderr_empty=True,source_sha256=before,
 gp_sha256=sha(GP) if mode.startswith(('two-','six-')) else None,stdout_sha256=sha(stdout),stderr_sha256=sha(stderr),
 byte_identical_to=str(target.relative_to(LANE)),scope=scope,original_problem_solved=False)
(out/(mode+'.receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=receipt['seconds'])))
