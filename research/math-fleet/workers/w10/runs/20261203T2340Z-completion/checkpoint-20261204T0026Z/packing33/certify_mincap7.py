"""Produce and independently replay the closed (2,5;5,2) partition certificate."""
from pathlib import Path
import sys, subprocess, resource, os, time, json, hashlib, lzma, shutil
ROOT=Path(__file__).resolve().parent
SOURCE=ROOT.parent/'worker-w10/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937'
sys.path.insert(0,str(SOURCE))
from trim import trim

def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
    cnf=ROOT/'mincap7/q2552.cnf'
    raw=cnf.with_suffix('.raw.lrat')
    compressed=cnf.with_suffix('.trim.lrat.xz')
    plain=cnf.with_suffix('.trim.lrat')
    def limits():
        os.sched_setaffinity(0,{1})
        resource.setrlimit(resource.RLIMIT_AS,(1800*1024**2,1800*1024**2))
        resource.setrlimit(resource.RLIMIT_FSIZE,(400*1024**2,400*1024**2))
    cmd=['/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical','-q','--seed=330702','--lrat','--no-binary','-t','240',str(cnf),str(raw)]
    start=time.monotonic()
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=270,preexec_fn=limits)
    cnf.with_suffix('.certificate.log').write_text(p.stdout)
    receipt={'command':cmd,'elapsed_seconds':time.monotonic()-start,'solver_exit':p.returncode,'scope':'only minimum-cap-seven partition q2552 with240 geometrically validated extra cuts','whole_root_solved':False,'official_checked':False,'cnf_sha256':digest(cnf)}
    if p.returncode==20:
        receipt.update(trim(raw,cnf,compressed))
        with lzma.open(compressed,'rb') as source,plain.open('wb') as dest:shutil.copyfileobj(source,dest)
        replay=subprocess.run(['node',str(SOURCE/'check_lrat.mjs'),str(cnf),str(plain)],capture_output=True,text=True)
        receipt['replay_exit']=replay.returncode
        receipt['replay_stdout']=replay.stdout
        receipt['replay_stderr']=replay.stderr
        receipt['compressed_sha256']=digest(compressed)
        if replay.returncode==0:
            receipt['checker']=json.loads(replay.stdout)
            assert receipt['checker']['empty'] is True
        receipt['raw_sha256']=digest(raw)
    cnf.with_suffix('.certificate.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)
if __name__=='__main__':main()
