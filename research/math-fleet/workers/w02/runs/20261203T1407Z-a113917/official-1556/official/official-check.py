"""Invoke the stock upstream checker on an isolated lint projection of the exact source bytes."""
from pathlib import Path
from datetime import datetime, timezone
from hashlib import sha256
import json,os,subprocess as sp,sys,time

w=Path(__file__).resolve().parent; up=w.parents[1]/'upstream-checker';runtime=Path('/workspace/scratch/993f2fea07fd/lean-env');fc=runtime/'fc';lock=Path('/workspace/scratch/5e79e4361529/fleet-math-work/research/math-fleet/tools/runtime_lock.sh');base='3be3bd66a6d532b66304868d18abbb23755bef4f';target='oeis-a113917.R1.H2.R1.H1';variant=w / ('grouped' if len(sys.argv)>2 and sys.argv[2]=='grouped' else '');projection=variant/'lint-input';candidate=variant/(target+'.lean');proof=(projection/'proofs'/(target+'.lean')).absolute();out=variant/'official';out.mkdir(exist_ok=True)

def git(repo,*args):return sp.check_output(['git','-C',repo,*args],text=True).strip()
def digest(path):return sha256(path.read_bytes()).hexdigest()
def now():return datetime.now(timezone.utc).isoformat(timespec='seconds')
expected=sys.argv[1];assert digest(candidate)==digest(proof)==expected
uphead=git(up,'rev-parse','HEAD');files=['tools/check.sh','tools/lint.py','tools/oma_stage.lean','tools/oma_audit.lean','tools/proof_checkout.py','tools/large_proofs.txt','data/catalog.json','data/extra.json','data/extra2.json','data/extra3.json.gz','data/placeholders.json','statements/oeis-a113917.lean','reductions/oeis-a113917.R1.lean','reductions/oeis-a113917.R1.H2.R1.lean'];inputs={}
for f in files:
 local=(projection/f if f.startswith(('statements/','reductions/')) else up/f);blob=git(up,'rev-parse',base+':'+f);assert blob==git(up,'rev-parse',uphead+':'+f)==git(up,'hash-object',str(local)),f;inputs[f]={'git_blob':blob,'sha256':digest(local)}
stock=[str(up/'tools/check.sh'),str(proof),str(out/'verdict.json')]
acquired=out/'lock-acquired-utc.txt'
cmd=['flock','--exclusive','--timeout','1800','--conflict-exit-code','75',str(runtime/'runtime.lock'),'bash','-c','date -u +%FT%TZ > "$1"; shift; exec "$@"','stock-checker-lock',str(acquired),*stock]
env={**os.environ,'OMA_ENV':str(runtime),'OMA_FC':str(fc),'OMA_CHECK_GIT_SOURCE':'1','PATH':str(runtime/'lean-4.33.1-linux/bin')+':'+os.environ['PATH'],'MATHLIB_CACHE_DIR':str(runtime/'download-cache'),'MATHLIB_NO_CACHE_ON_UPDATE':'1'}
receipt={'target':target,'proof_path':'proofs/'+target+'.lean','standalone_source':str(candidate),'candidate_sha256':expected,'candidate_git_blob':git(up,'hash-object',str(proof)),'bytes':proof.stat().st_size,'checker_head':uphead,'matching_upstream':base,'inputs':inputs,'formal_conjectures':git(fc,'rev-parse','HEAD'),'mathlib':git(fc/'.lake/packages/mathlib','rev-parse','HEAD'),'toolchain':(fc/'lean-toolchain').read_text().strip(),'lean_version':sp.check_output(['lean','--version'],text=True,env=env).strip(),'cwd':str(projection),'command':cmd,'git_source_mode':True,'stock_argv':stock,'lock_acquisition_file':str(acquired),'started_at':now()}
rpath=out/'command-receipt.json';rpath.write_text(json.dumps(receipt,indent=2)+'\n');start=time.monotonic()
with (out/'stdout.log').open('wb') as a, (out/'stderr.log').open('wb') as b: p=sp.run(cmd,cwd=projection,env=env,stdout=a,stderr=b)
receipt.update({'exit':p.returncode,'finished_at':now(),'elapsed_seconds':round(time.monotonic()-start,3),'sha256_after':digest(proof)})
if acquired.exists():receipt['exclusive_lock_acquired_at']=acquired.read_text().strip()
if (out/'verdict.json').exists():receipt['verdict']=json.loads((out/'verdict.json').read_text());receipt['verdict_sha256']=digest(out/'verdict.json')
rpath.write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({k:receipt[k] for k in ['exit','elapsed_seconds','candidate_sha256']}));sys.exit(p.returncode)
