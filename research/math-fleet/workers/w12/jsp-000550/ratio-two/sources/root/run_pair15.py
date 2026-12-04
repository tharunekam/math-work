"""Bounded discovery/certification job; partial data never becomes a proof receipt."""
from pathlib import Path
import os,subprocess,datetime,time,json,hashlib
R=Path(__file__).resolve().parents[1]
runtime=Path('/workspace/scratch/f1d5558bde9c/cube-research/elliptic/runtime/usr')
gp=runtime/'bin/gp';env=dict(os.environ,LD_LIBRARY_PATH=str(runtime/'lib/x86_64-linux-gnu'))
paths=[R/'general/ratio2/classes.gp',R/'general/ratio2/pair.gp',R/'root/ratio2-pair15.gp']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
inputs={str(p.relative_to(R)):sha(p) for p in paths}
cmd=[str(gp),'-fq','-s','512M',*[str(p) for p in paths]]
start=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
out=R/'root/ratio2-pair15.stdout';err=R/'root/ratio2-pair15.stderr'
with out.open('w') as fo,err.open('w') as fe:
    job=subprocess.Popen(cmd,cwd=R/'general',env=env,stdout=fo,stderr=fe,text=True)
    try:
        rc=job.wait(timeout=300);timed_out=False
    except subprocess.TimeoutExpired:
        job.kill();rc=job.wait();timed_out=True
text=out.read_text();errors=err.read_text()
done=not timed_out and rc==0 and not errors and 'PAIR15 COMPLETE ' in text
receipt={'started_at':start,'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'seconds':time.monotonic()-tick,'command':cmd,'source_sha256':inputs,'exit_code':rc,
    'timed_out':timed_out,'stderr_empty':not errors,'completed':done,
    'class_quotient_certified':done and 'PAIR15 CLASS QUOTIENT CERTIFIED 1 ' in text,
    'S_class_odd_certified':done and 'PAIR15 S CLASS ODD CERTIFIED 1' in text,
    'full_unit_group_certified':False,'stdout_sha256':sha(out),'stderr_sha256':sha(err)}
assert all(sha(p)==inputs[str(p.relative_to(R))] for p in paths)
(R/'root/ratio2-pair15.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
