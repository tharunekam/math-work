from pathlib import Path
from hashlib import sha256
import datetime,json,os,resource,subprocess,sys,time
base=Path(__file__).resolve().parent
label=sys.argv[1]
solver=Path(sys.argv[2]).resolve()
cnf=base/(label+'.cnf')
inp=json.loads((base/'inputs.json').read_text())['formulas'][label]
assert sha256(cnf.read_bytes()).hexdigest()==inp['sha256']
args=[str(solver),'--lrat','--no-binary','-t','480',str(cnf),str(base/(label+'.lrat'))]
def limit():
 resource.setrlimit(resource.RLIMIT_FSIZE,(96<<20,96<<20))
 os.nice(5)
start=time.monotonic()
with (base/(label+'.log')).open('wb') as log:
 try:
  result=subprocess.run(args,stdout=log,stderr=subprocess.STDOUT,timeout=780,preexec_fn=limit)
  status=result.returncode
 except subprocess.TimeoutExpired:
  status='timeout-780s'
proof=base/(label+'.lrat')
receipt={'label':label,'cnf':inp,'solver_path':str(solver),'solver_sha256':sha256(solver.read_bytes()).hexdigest(),'version':subprocess.check_output([str(solver),'--version'],text=True).strip(),'command':args,'exit':status,'seconds':round(time.monotonic()-start,3),'completed':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lrat_bytes':proof.stat().st_size if proof.exists() else None,'lrat_sha256':sha256(proof.read_bytes()).hexdigest() if proof.exists() else None,'scope':'External whole-formula search; independently verified LRAT and then a stock Lean theorem are separate checks.'}
(base/(label+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt),flush=True)
