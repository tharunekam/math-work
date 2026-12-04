from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
import json, os, resource, signal, subprocess, time
root=Path(__file__).resolve().parent
solver=Path('/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical')
stamp=lambda: datetime.now(timezone.utc).isoformat()
digest=lambda p:sha256(p.read_bytes()).hexdigest()
proof=root/'solver.lrat.xz'; log=root/'solver.log'
assert json.loads((root/'prefix-replay.json').read_text())['extended_sha256']==digest(root/'strengthened.cnf')
assert not proof.exists()
available=os.sched_getaffinity(0)
cpu=sorted(available)[1]
os.sched_setaffinity(0,{cpu})
resource.setrlimit(resource.RLIMIT_AS,(1800*1024**2,1800*1024**2))
resource.setrlimit(resource.RLIMIT_FSIZE,(475*1024**2,475*1024**2))
cmd=[str(solver),'--unsat','--lrat','--no-binary','--seed=21429433','-t','900','strengthened.cnf',proof.name]
env={**os.environ,'XZ_OPT':'-1 --threads=1'}
start=stamp(); timer=time.monotonic()
with log.open('w') as f:
    proc=subprocess.Popen(cmd,stdout=f,stderr=subprocess.STDOUT,cwd=root,env=env)
    reason=None
    while proc.poll() is None:
        size=proof.stat().st_size if proof.exists() else 0
        elapsed=time.monotonic()-timer
        if reason is None and (size>455*1024**2 or elapsed>945):
            reason='output budget' if size>455*1024**2 else 'wall-time budget'
            proc.send_signal(signal.SIGTERM)
        (root/'progress.json').write_text(json.dumps(dict(started_at=start,checked_at=stamp(),elapsed_seconds=round(elapsed,1),written_proof_bytes=size,termination_request=reason))+'\n')
        time.sleep(3)
rc=proc.returncode
def stream_digest(path):
    h=sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda:f.read(1024*1024),b''):h.update(chunk)
    return h.hexdigest()
result=dict(command=cmd,solver_sha256=digest(solver),solver_version=subprocess.check_output([str(solver),'--version']).decode().strip(),started_at=start,finished_at=stamp(),elapsed_seconds=round(time.monotonic()-timer,2),cpu_affinity=[cpu],memory_limit_mib=1800,maximum_writable_file_mib=475,compressed_lrat_bytes=proof.stat().st_size if proof.exists() else None,compressed_lrat_sha256=stream_digest(proof) if proof.exists() else None,solver_log_sha256=digest(log),solver_exit_code=rc,solver_status={0:'UNKNOWN',10:'SAT',20:'UNSAT'}.get(rc,'INTERRUPTED' if reason else 'ERROR'),stop_reason=reason,root_result='Pending independent replay for UNSAT or coordinate verification for SAT' if rc in (10,20) else 'Unresolved')
(root/'solver-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
