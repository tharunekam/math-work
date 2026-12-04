#!/usr/bin/env python3
"""Capture the independently implemented permutation controls for the sign lemma."""
import datetime,json,subprocess,time
from replay_ratio2 import LANE,GP,ENV,sha
base=LANE/'root/jacobi-review'
names=['jacobi_sign.py','verify.py','ideal_snf.gp','ODD_GROUP_SIGN.md']
before={n:sha(base/n) for n in names}
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
cmd=['python3','verify.py','--gp',str(GP)]
r=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=300)
(base/'actual.stdout').write_bytes(r.stdout);(base/'actual.stderr').write_bytes(r.stderr)
assert r.returncode==0 and not r.stderr,(r.returncode,r.stderr.decode())
a=json.loads(r.stdout)
assert a['exact_control_digest']=='283d86c719164214571139fca121d61b0e97f5cb9b600f9363c547627a6ce8bb'
assert a['counts']==dict(automorphisms=12383,endomorphisms=21692,lift_checks=12383,negative_signs=6192,nonautomorphisms=9309)
assert (a['quadratic_ideal_hnfs'],a['quadratic_ring_unit_controls'],a['integer_residue_controls'])==(28,337,8283)
assert before=={n:sha(base/n) for n in names}
(base/'verified.json').write_bytes(r.stdout)
receipt=dict(started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
 command=cmd,returncode=0,stderr_empty=True,source_sha256=before,gp_sha256=sha(GP),
 stdout_sha256=sha(base/'actual.stdout'),stderr_sha256=sha(base/'actual.stderr'),
 scope='Exact finite permutation, matrix-lift and ideal-HNF controls. The general sign theorem is proved in ODD_GROUP_SIGN.md; no pairing value is inferred.')
(base/'actual.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
freeze=names+['verified.json','actual.stdout','actual.stderr','actual.receipt.json']
(base/'JACOBI_SHA256SUMS').write_text(''.join(sha(base/n)+'  '+n+'\n' for n in freeze))
print(json.dumps(dict(verified=True,seconds=receipt['seconds'],manifest_sha256=sha(base/'JACOBI_SHA256SUMS'))))
