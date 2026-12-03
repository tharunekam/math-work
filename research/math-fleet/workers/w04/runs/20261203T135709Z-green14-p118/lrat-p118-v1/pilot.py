from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import resource
import shutil
import signal
import subprocess
import tempfile
import time

dest = Path(__file__).resolve().parent
root = dest.parent.parent
source = root / 'fleet-w04/sat-diagnostic/h4-p118.cnf'
solver = root / 'lean-runtime/lean-4.33.1-linux/bin/cadical'
pin = '8478f4826afe9f81c6665175915df57d71f9083169b6fb418a7458d485f60ead'
solver_pin = '8e92f427cfb72072fc605ec6d5f641443c35921b29c39ab2f027776cd533afce'
def sha(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def now(): return datetime.now(timezone.utc).isoformat()
def dump(name,v):
    tmp=dest/(name+'.pending')
    tmp.write_text(json.dumps(v,indent=2)+'\n')
    tmp.replace(dest/name)
def log(name, v):
    with (dest/name).open('a') as f: print(json.dumps(v),file=f,flush=True)
def memory():
    for line in Path('/proc/meminfo').read_text().splitlines():
        if line.startswith('MemAvailable:'): return int(line.split()[1])*1024
def limited():
    os.setsid()
    resource.setrlimit(resource.RLIMIT_FSIZE,(1_280*1024**2,1_280*1024**2))
    resource.setrlimit(resource.RLIMIT_CPU,(302,307))
if (dest/'run.json').exists(): raise SystemExit('This immutable run already exists')
assert sha(source)==pin and sha(solver)==solver_pin
lines=source.read_text().splitlines()
assert lines[0]=='p cnf 218 13374' and len(lines)==13375
assert [int(v.split()[0]) for v in lines[-12:]]==[218,119,-109,-110,-111,-112,-113,-114,-115,-116,-117,-118]
staged=dest/'h4-p118.cnf'
shutil.copyfile(source,staged)
assert sha(staged)==pin
work=Path(tempfile.mkdtemp(prefix='w04-green-h2-p118-',dir='/tmp'))
trace=work/'p118.blrat.gz'
cmd=[str(solver),'--lrat','--binary','-t','300',str(staged),str(trace)]
env={k:v for k,v in os.environ.items() if not k.startswith('CADICAL_')}
info={'target':'Green14.W_3_15.R1.H1.R1.H3.R1.H3.R1.H4.R1.H2','scope':'Complete p118 finite board with 218 variables, all 13,374 clauses and no residual units. Native-only certificate generation pilot.','input_source':str(source),'input_sha256_before':sha(source),'staged_input_sha256_before':sha(staged),'input_bytes':staged.stat().st_size,'clauses':13374,'variables':218,'ordered_units':[218,119,-109,-110,-111,-112,-113,-114,-115,-116,-117,-118],'solver_path':str(solver),'solver_version':'2.1.2','solver_sha256':sha(solver),'command':cmd,'pilot_sha256':sha(Path(__file__)),'working_directory':str(dest),'started_at':now(),'proof_format':'binary LRAT with transparent gzip through CaDiCaL; temporary storage on /tmp','sat_solver_wall_limit_seconds':300,'external_wall_grace_seconds':6,'absolute_process_cpu_hard_limit_s':307,'single_file_cap_bytes':1280*1024**2,'minimum_tmp_free_bytes':768*1024**2,'minimum_memory_available_bytes':1024**3,'input_unchanged':None,'solver_terminated':False,'lean_checked':False,'official_checker_run':False,'kernel_verified_full_target':False}
dump('run.json',info);begin=time.monotonic();stop=None
with (dest/'solver.stdout').open('xb') as out,(dest/'solver.stderr').open('xb') as err:
    proc=subprocess.Popen(cmd,stdout=out,stderr=err,cwd=dest,env=env,preexec_fn=limited)
    last=-30
    while proc.poll() is None:
        elapsed=time.monotonic()-begin
        if elapsed-last>=15:
            trace_size=trace.stat().st_size if trace.exists() else 0
            cur={'at':now(),'elapsed_seconds':round(elapsed,3),'compressed_trace_bytes':trace_size,'tmp_available_bytes':shutil.disk_usage(work).free,'mem_available_bytes':memory()}
            log('progress.jsonl',cur);last=elapsed
            if cur['tmp_available_bytes']<info['minimum_tmp_free_bytes'] or cur['mem_available_bytes']<info['minimum_memory_available_bytes'] or trace_size>info['single_file_cap_bytes']-16*1024**2:
                stop='resource_guard'
        if elapsed>306: stop='external_wall_limit'
        if stop:
            os.killpg(proc.pid,signal.SIGTERM)
            try: proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid,signal.SIGKILL);proc.wait()
            break
        time.sleep(0.35)
    code=proc.wait()
elapsed=time.monotonic()-begin
out=(dest/'solver.stdout').read_text(errors='replace').splitlines()
err=(dest/'solver.stderr').read_text(errors='replace').splitlines()
size=trace.stat().st_size if trace.exists() else 0
saw_unsat='s UNSATISFIABLE' in out
complete=code==20 and saw_unsat and size>0 and stop is None
info.update(solver_terminated=True,finished_at=now(),wall_seconds=round(elapsed,3),exit_code=code,external_stop=stop,
    solver_status_lines=[x for x in out if x.startswith('s ')],timed_out=any('time limit' in x.lower() and ('exceeded' in x.lower() or 'reached' in x.lower()) for x in out+err) or (elapsed>=299 and code!=20),
    compressed_trace_bytes=size,compressed_trace_sha256=sha(trace) if size else None,complete_native_unsat=complete,input_sha256_after=sha(source),
    staged_input_sha256_after=sha(staged),solver_sha256_after=sha(solver),children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    solver_stdout_sha256=sha(dest/'solver.stdout'),solver_stderr_sha256=sha(dest/'solver.stderr'),progress_sha256=sha(dest/'progress.jsonl'))
info['input_unchanged']=info['input_sha256_after']==info['input_sha256_before']==info['staged_input_sha256_before']==info['staged_input_sha256_after']
if complete:
    if shutil.disk_usage(dest).free>size+320*1024**2:
        final=dest/'p118.blrat.gz';shutil.move(str(trace),final);work.rmdir()
    else: final=trace
    info['complete_certificate_path']=str(final)
    info['outcome']='solver_reported_unsat_with_trace_pending_structural_validation'
else:
    if size:
        import gzip
        decoded=0; h=hashlib.sha256();first=None;tail=b''
        try:
            with gzip.open(trace,'rb') as f:
                while chunk:=f.read(4*1024**2):
                    if first is None:first=chunk[:256]
                    tail=chunk[-256:];decoded+=len(chunk);h.update(chunk)
            info['gzip_to_end']=True
        except (EOFError,OSError) as error:
            info['gzip_to_end']=False;info['gzip_read_error']=str(error)
        if first: (dest/'partial-header.bin').write_bytes(first)
        if tail: (dest/'partial-tail.bin').write_bytes(tail)
        info['partial_decompressed_bytes_read']=decoded;info['partial_decompressed_sha256']=h.hexdigest()
        trace.unlink()
    if not list(work.iterdir()): work.rmdir()
    info['partial_payload_retention']='Captured size and SHA-256; removed incomplete trace after measurement.'
    info['outcome']='no_complete_certificate'
dump('run.json',info)
print(json.dumps({k:info.get(k) for k in ('outcome','exit_code','wall_seconds','compressed_trace_bytes','partial_decompressed_bytes_read','complete_certificate_path','input_unchanged','timed_out')}),flush=True)
