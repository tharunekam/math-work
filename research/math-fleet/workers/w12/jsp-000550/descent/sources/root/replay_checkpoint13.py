#!/usr/bin/env python3
"""Replay frozen range proofs and root-number data, recording exact scopes."""
import datetime,json,subprocess,sys,time
from replay_ratio2 import LANE,GP,ENV,sha,manifest
mode=sys.argv[1];out=LANE/'root/checkpoint13-replay';out.mkdir(parents=True,exist_ok=True)
extra=None; extra_prefix=None; post_cmd=None; post_target=None; additional_manifest=None
if mode=='six-root-number':
 base=LANE/'c/ratio6/root-number';mf='MANIFEST.sha256';expected='receipt.txt'
 extra=LANE/'root/root_number_prime_audit.gp'
 extra_prefix='ROOT PRIME SUPPORT CERTIFIED '
 cmd=[str(GP),'-fq','-s','512M','../../next-ratio/fields.gp','../pair.gp','roots.gp',str(extra)]
elif mode in ('prime-support','band-limit','large-height'):
 base=LANE/('search2/original-'+mode);mf={'prime-support':'SUPPORT_SHA256SUMS','band-limit':'BAND_SHA256SUMS','large-height':'LARGE_SHA256SUMS'}[mode];expected='verified.json'
 cmd=[sys.executable,'verify.py']
elif mode=='six-extra-selmer':
 base=LANE/'c/ratio6/extra-symbols';mf='MANIFEST.sha256';expected='receipt.txt'
 cmd=[str(GP),'-fq','-s','768M','../../next-ratio/fields.gp','../pair.gp','../mask3/anchor_basis.gp','../mask3/mask3sel.gp','sources.gp','reciprocity.gp','local_cubic.gp']
 post_cmd=[sys.executable,'intersect.py',str(out/(mode+'.stdout'))];post_target='intersection.json'
elif mode=='six-class304':
 base=LANE/'c/ratio6/ct-conics';mf='FIRST_SHA256SUMS';expected='first_receipt.txt'
 extra=LANE/'root/class304_cover_audit.gp';extra_prefix='ROOT FULL ELLIPTIC COVER VERIFIED'
 cmd=[str(GP),'-fq','-s','512M','../../next-ratio/fields.gp','../pair.gp','../mask3/anchor_basis.gp','../mask3/mask3sel.gp','../extra-symbols/sources.gp','first.gp',str(extra)]
elif mode in ('two-class10649644','two-class2277420'):
 mask=mode.removeprefix('two-class')
 base=LANE/'general/ratio2/matching-pairing/verified';mf='CLASS'+mask+'_SHA256SUMS';expected='cover'+mask+'.json'
 cmd=[sys.executable,'verify.py','--gp',str(GP),'--mask',mask]
 if mask!='10649644':additional_manifest='CLASS10649644_SHA256SUMS'
else:raise ValueError(mode)
before=manifest(base,mf)
if additional_manifest:before.update(manifest(base,additional_manifest))
if extra:before[str(extra.relative_to(LANE))]=sha(extra)
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=600)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr');stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
assert run.returncode==0 and not run.stderr,(mode,run.returncode,run.stderr.decode())
exp=(base/expected).read_bytes()
if extra:
 assert run.stdout.startswith(exp)
 tail=run.stdout[len(exp):].decode();assert tail.startswith(extra_prefix) and tail.count('\n')==1,tail
else:assert run.stdout==exp,mode
post_receipt=None
if post_cmd:
 post=subprocess.run(post_cmd,cwd=base,env=ENV,capture_output=True,timeout=60)
 ps=out/(mode+'.intersection.stdout');pe=out/(mode+'.intersection.stderr');ps.write_bytes(post.stdout);pe.write_bytes(post.stderr)
 assert post.returncode==0 and not post.stderr,(post.returncode,post.stderr.decode())
 assert post.stdout==(base/post_target).read_bytes()
 post_receipt=dict(command=post_cmd,returncode=0,stderr_empty=True,stdout_sha256=sha(ps),byte_identical_to=str((base/post_target).relative_to(LANE)))
after=manifest(base,mf)
if additional_manifest:after.update(manifest(base,additional_manifest))
if extra:after[str(extra.relative_to(LANE))]=sha(extra)
assert after==before
rec=dict(mode=mode,started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
 command=cmd,returncode=0,stderr_empty=True,source_sha256=before,gp_sha256=sha(GP) if mode.startswith(('six-','two-')) else None,
 stdout_sha256=sha(stdout),byte_identical_primary_output=str((base/expected).relative_to(LANE)),
 extra_independent_audit=tail.strip() if extra else None,post_processing=post_receipt,
 scope='Actual source replay. Range theorem and finite controls retain their written scope. Root numbers, auxiliary conic witnesses, quartic covers, and constructed Selmer subspaces imply no full rank bound or complete original solution.')
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=rec['seconds'])))
