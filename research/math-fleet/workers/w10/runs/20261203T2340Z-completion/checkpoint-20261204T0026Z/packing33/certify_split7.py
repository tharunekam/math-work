"""Certify fixed-signature q2552 branches; retain exact CNF/proof replay hashes."""
from pathlib import Path
from itertools import product
import sys,os,resource,subprocess,time,json,lzma,shutil,hashlib
ROOT=Path(__file__).resolve().parent
SOURCE=ROOT.parent/'worker-w10/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937'
sys.path.insert(0,str(SOURCE))
from trim import trim
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def limits():
    os.sched_setaffinity(0,{1})
    resource.setrlimit(resource.RLIMIT_AS,(1800*1024**2,1800*1024**2))
    resource.setrlimit(resource.RLIMIT_FSIZE,(200*1024**2,200*1024**2))
def run(i,j):
    cnf=ROOT/f'mincap7/split/p{i}{j}.cnf'
    previous=json.loads(cnf.with_suffix('.result.json').read_text());assert previous['status']=='UNSAT'
    raw=cnf.with_suffix('.raw.lrat');xz=cnf.with_suffix('.trim.lrat.xz');plain=cnf.with_suffix('.trim.lrat')
    old=cnf.with_suffix('.certificate.json')
    if old.exists():
        saved=json.loads(old.read_text())
        if saved.get('replay_exit')==0 and saved.get('checker',{}).get('empty') is True and saved.get('cnf_sha256')==digest(cnf) and xz.exists() and saved.get('compressed_sha256')==digest(xz):
            print(json.dumps({'patterns':[i,j],'reused_exact_verified_certificate':True}),flush=True)
            return
    cmd=previous['command'][:-3]+['--lrat','--no-binary','-t','90',str(cnf),str(raw)]
    # Previous tail is `-t seconds cnf`; replace it, retaining the exact seed/options.
    st=time.monotonic();p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,preexec_fn=limits,timeout=120)
    cnf.with_suffix('.certificate.log').write_text(p.stdout)
    receipt={'patterns':[i,j],'command':cmd,'solver_exit':p.returncode,'elapsed_seconds':time.monotonic()-st,'scope':'fixed-signature q2552 branch only','whole_root_solved':False,'official_checked':False,'cnf_sha256':digest(cnf),'raw_sha256':digest(raw) if raw.exists() else None,'raw_bytes':raw.stat().st_size if raw.exists() else 0}
    if p.returncode==20:
        receipt.update(trim(raw,cnf,xz))
        with lzma.open(xz,'rb') as s,plain.open('wb') as t:shutil.copyfileobj(s,t)
        checked=subprocess.run(['node',str(SOURCE/'check_lrat.mjs'),str(cnf),str(plain)],capture_output=True,text=True)
        receipt['replay_exit']=checked.returncode;receipt['replay_output']=checked.stdout;receipt['replay_error']=checked.stderr
        if checked.returncode==0:
            receipt['checker']=json.loads(checked.stdout);assert receipt['checker']['empty']
            receipt['compressed_sha256']=digest(xz)
            raw.unlink();plain.unlink();receipt['raw_and_plain_removed_after_success']=True
    if raw.exists() and p.returncode!=20:
        raw.unlink();receipt['incomplete_raw_removed_after_hashing']=True
    cnf.with_suffix('.certificate.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt),flush=True)
if __name__=='__main__':
    cases=[(int(sys.argv[1]),int(sys.argv[2]))] if len(sys.argv)>2 else list(product(range(4),repeat=2))
    for i,j in cases:run(i,j)
