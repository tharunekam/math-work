from datetime import datetime, timezone
from pathlib import Path
import gzip
import hashlib
import json
import os
import resource
import shutil
import subprocess
import sys
import tempfile
import time

dest=Path(__file__).resolve().parent
source=dest/'p118.blrat.gz'
dimacs=dest/'h4-p118.cnf'
program=dest/'trim-binary.cpp'
def digest(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def raw_digest(p):
    with gzip.open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def dump(p,data): p.write_text(json.dumps(data,indent=2)+'\n')
def clock(): return datetime.now(timezone.utc).isoformat()
expected_trace='4164e277574b625b05962a137e5b47050c0320271a77273512902b4f1779dc4d'
expected_cnf='8478f4826afe9f81c6665175915df57d71f9083169b6fb418a7458d485f60ead'
if (dest/'trim-result.json').exists(): sys.exit('Prior terminal trimming receipt exists')
if digest(source)!=expected_trace or digest(dimacs)!=expected_cnf: sys.exit('Unexpected input')
temp=Path(tempfile.mkdtemp(prefix='w04-p118-trim-',dir='/tmp'))
blocks=temp/'blocks';blocks.mkdir()
binary=temp/'trim-binary';output=temp/'p118.core.blrat.gz'
compile_command=['g++','-O2','-Wall','-Wextra','-std=c++17',str(program),'-lz','-o',str(binary)]
subprocess.run(compile_command,check=True)
cmd=[str(binary),str(source),str(dimacs),str(blocks),str(output)]
def limited():
    cap=500*1024**2
    resource.setrlimit(resource.RLIMIT_AS,(cap,cap))
    resource.setrlimit(resource.RLIMIT_CPU,(540,550))
now=clock();t=time.monotonic()
with (dest/'trim.stdout').open('xb') as out,(dest/'trim.stderr').open('xb') as err:
    proc=subprocess.Popen(cmd,stdout=out,stderr=err,preexec_fn=limited)
    peak_rss=peak_blocks=0
    minimum_mem=None
    stop=None
    last=-10
    while proc.poll() is None:
        elapsed=time.monotonic()-t
        status=Path('/proc')/str(proc.pid)/'status'
        rss=next((int(x.split()[1])*1024 for x in status.read_text().splitlines() if x.startswith('VmRSS:')),0) if status.exists() else 0
        mem=next(int(x.split()[1])*1024 for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:'))
        sizes=[]
        for x in blocks.iterdir():
            try: sizes.append(x.stat().st_size)
            except FileNotFoundError: pass
        index_bytes=sum(sizes);peak_rss=max(peak_rss,rss);peak_blocks=max(peak_blocks,index_bytes)
        minimum_mem=mem if minimum_mem is None else min(minimum_mem,mem)
        if elapsed-last>=8:
            with (dest/'trim-progress.jsonl').open('a') as log:
                print(json.dumps({'at':clock(),'elapsed_s':round(elapsed,2),'rss_bytes':rss,'compressed_index_bytes':index_bytes,'system_available_memory_bytes':mem}),file=log)
            last=elapsed
        if rss>500*1024**2 or index_bytes>350*1024**2 or mem<1100*1024**2 or elapsed>580:
            stop='resource_or_wall_guard';proc.terminate();proc.wait(timeout=3);break
        time.sleep(0.4)
    proc.wait()
duration=round(time.monotonic()-t,3)
report={'started_at':now,'finished_at':clock(),'elapsed_seconds':duration,'exit_code':proc.returncode,'trim_cpp_sha256':digest(program),'trim_executable_sha256':digest(binary),'trim_compiler':compile_command,'command':cmd,'children_peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'observed_trimmer_peak_rss_bytes':peak_rss,'observed_peak_temp_index_bytes':peak_blocks,'minimum_observed_system_available_memory_bytes':minimum_mem,'resource_guard_stop':stop,'input_dimacs_sha256':expected_cnf,'input_trace_compressed_sha256':expected_trace,'trim_scope':'Backward dependency closure from the final empty clause; keep all original DIMACS clause IDs, remove deletions, densely renumber retained learned clauses. Replay each retained RUP hint chain against the original geometric CNF and earlier retained clauses using fresh negated-clause assignments. Each clause is checked once. No RAT actions are admitted.','formal_lean_check':False,'native_checked_full_board':False,'solver_rerun':False}
if proc.returncode==0:
    stats=json.loads((dest/'trim.stdout').read_text())
    assert stats['all_retained_rup_steps_replayed'] and stats['rat_additions']==0
    report.update(native_checked_full_board=True,statistics=stats,raw_input_trace_sha256=raw_digest(source),
        trimmed_proof_binary_sha256=raw_digest(output),trimmed_proof_gzip_sha256=digest(output))
    if shutil.disk_usage(dest).free>output.stat().st_size+160*1024**2:
        final=dest/output.name;shutil.move(str(output),final)
    else:
        final=output
    report['trimmed_local_path']=str(final)
    report['fits_524288_byte_cap_as_binary']=stats['binary_bytes']<=524288
    report['fits_524288_byte_cap_as_gzip']=stats['gzip_bytes']<=524288
else:
    report['failure']=(dest/'trim.stderr').read_text()
    if output.exists(): output.unlink()
    for block in blocks.iterdir():block.unlink()
report['solver_trace_unchanged']=digest(source)==expected_trace
report['input_cnf_unchanged']=digest(dimacs)==expected_cnf
report['trim_runner_sha256']=digest(Path(__file__))
dump(dest/'trim-result.json',report)
binary.unlink();blocks.rmdir()
if not list(temp.iterdir()):temp.rmdir()
print(json.dumps(report),flush=True)
sys.exit(proc.returncode)
