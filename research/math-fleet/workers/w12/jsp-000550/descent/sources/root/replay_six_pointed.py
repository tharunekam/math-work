#!/usr/bin/env python3
"""Actual replay of the three known-saturation certificates (no global rank bound)."""
import datetime, json, subprocess, sys, time
from replay_ratio2 import LANE, GP, ENV, sha, manifest
base=LANE/'c/ratio6';out=LANE/'root/six-pointed-replay';out.mkdir(parents=True,exist_ok=True)
before=manifest(base,'POINTED_SHA256SUMS');rows=[]
def run(label,cmd,expected,transform=lambda b:b):
    start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
    p=subprocess.run(cmd,cwd=base,env=ENV,capture_output=True,timeout=300)
    stdout=out/(label+'.stdout');stderr=out/(label+'.stderr');stdout.write_bytes(p.stdout);stderr.write_bytes(p.stderr)
    assert p.returncode==0 and not p.stderr,(label,p.returncode,p.stderr.decode())
    payload=transform(p.stdout);target=out/(label+'.verified');target.write_bytes(payload)
    assert payload==(base/expected).read_bytes(),label
    rows.append(dict(label=label,command=cmd,started_at=start,seconds=time.monotonic()-tick,returncode=0,stderr_empty=True,
        stdout_sha256=sha(stdout),verified_sha256=sha(target),byte_identical_to=str((base/expected).relative_to(LANE))))
    return target
jets=run('jets',[str(GP),'-fq','-s','512M','../next-ratio/fields.gp','pair.gp','prime173.gp','jets.gp'],'jets173.txt')
ints=run('intersection',[sys.executable,'../ratio2-controls/finite_directions.py',str(jets)],'intersection173.json')
def algebra(b):
    lines=[line[len(b'ALGEBRA '):] for line in b.splitlines(keepends=True) if line.startswith(b'ALGEBRA ')]
    assert len(lines)==1
    return b''.join(lines)
run('algebra',[str(GP),'-fq','-s','512M','../next-ratio/fields.gp','pair.gp','export.gp'],'algebra.json',algebra)
run('binding',[sys.executable,'bind.py',str(jets),str(ints)],'binding.txt')
assert manifest(base,'POINTED_SHA256SUMS')==before
receipt=dict(source_sha256=before,gp_sha256=sha(GP),replays=rows,scope='Complete rational-direction classification only inside the three known rank-two saturations. No global elliptic rank upper bound or complete coefficient-six solution.')
(out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(dict(verified=True,replays=len(rows),seconds=sum(r['seconds'] for r in rows))))
