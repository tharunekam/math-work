#!/usr/bin/env python3
"""Independently rerun finite controls and rebuild the determinant Lean proof."""
from pathlib import Path
import datetime, hashlib, json, subprocess, sys, time
from replay_ratio2 import LANE, manifest, sha

base=LANE/'search2/original-gap-audit'
out=LANE/'root/original-replay'
out.mkdir(parents=True,exist_ok=True)
frozen=manifest(base,'ORIGINAL_SHA256SUMS')
def dependencies():
    result={}
    for line in (base/'DEPENDENCIES.sha256').read_text().splitlines():
        digest,name=line.split(maxsplit=1);p=(base/name).resolve()
        assert p.is_relative_to(LANE.parent.resolve()) and sha(p)==digest,(name,digest)
        result[str(p.relative_to(LANE.parent))]=digest
    return result
deps=dependencies()
mode=sys.argv[1]
if mode=='controls':
    cmd=[sys.executable,str(base/'controls.py')]
    expected=base/'controls.json'
elif mode=='lean':
    cmd=[sys.executable,str(base/'replay_lean.py'),'--runner',str(LANE.parent/'runtime-audit/run_lean.py'),'--transport',str(LANE/'c/Transport.lean')]
    expected=base/'clean_lean_replay.json'
else:raise ValueError(mode)
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
run=subprocess.run(cmd,cwd=base,capture_output=True,timeout=180)
stdout=out/(mode+'.stdout');stderr=out/(mode+'.stderr')
stdout.write_bytes(run.stdout);stderr.write_bytes(run.stderr)
if run.returncode==75:
    rec=dict(started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        returncode=75,runtime_lock_busy=True,proof_checked=False,source_sha256=frozen,
        dependency_sha256=deps,stderr=run.stderr.decode(),scope='Shared runtime unavailable; no proof verdict.')
    (out/'lean.busy.json').write_text(json.dumps(rec,indent=2)+'\n')
    print(json.dumps(dict(mode=mode,verified=False,runtime_lock_busy=True)))
    sys.exit(75)
assert run.returncode==0 and not run.stderr,(run.returncode,run.stderr.decode())
assert run.stdout==expected.read_bytes(),mode
assert manifest(base,'ORIGINAL_SHA256SUMS')==frozen
assert dependencies()==deps
data=json.loads(run.stdout)
if mode=='lean':
    assert [r['source'] for r in data['proofs']]==['Transport.lean','TwoPrimePowerObstruction.lean']
    for r in data['proofs']:
        assert r['exit_code']==0 and 'sorryAx' not in r['log'] and 'warning:' not in r['log']
        assert 'depends on axioms: [propext, Classical.choice, Quot.sound]' in r['log']
rec=dict(started_at=start,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=time.monotonic()-tick,
    mode=mode,command=cmd,returncode=0,stderr_empty=True,byte_identical_to=str(expected.relative_to(LANE)),
    stdout_sha256=sha(stdout),source_sha256=frozen,dependency_sha256=deps,
    scope='Finite controls or exact determinant obstruction only; published-input asymptotic arguments are written proofs. The original all-length conjecture is unresolved.')
(out/(mode+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(dict(mode=mode,verified=True,seconds=rec['seconds'])))
