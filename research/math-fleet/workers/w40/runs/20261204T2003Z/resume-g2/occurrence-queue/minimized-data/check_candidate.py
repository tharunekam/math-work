"""Run the pinned Lean checker/compiled predicate, store exact command and bound scope for each receipt."""
from pathlib import Path
from hashlib import sha256
import json,os,subprocess,sys,time
work,dest=map(Path,sys.argv[1:3]);kind=sys.argv[3];lean=os.environ['L']
vers=subprocess.check_output([lean,'--version'],text=True).strip()
name='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean'
src=(work/'Full.lean').read_bytes();base=Path(os.environ['W'])/'latest-lint'
target=base/'proofs'/name
if kind=='lint':
 target.write_bytes(src);cwd=base;cmd=['python','-I','tools/lint.py','proofs/'+name,'data/catalog.json']
else:
 cwd=work
 cmd=[lean,*sys.argv[4:]]
limit=1200 if kind!='kernel191' else 240
start=time.monotonic()
try:
 cp=subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=limit,text=True)
 exit=cp.returncode;stdout=cp.stdout
except subprocess.TimeoutExpired as e:
 exit=124;stdout=e.stdout or '';stdout=stdout.decode() if isinstance(stdout,bytes) else stdout
out={'scope':kind,'commit':subprocess.check_output(['git','-C',base,'rev-parse','HEAD'],text=True).strip(),'version':vers,'source_bytes':len(src),'sha256':sha256(src).hexdigest(),'cwd':str(cwd),'command':cmd,'exit':exit,'seconds':round(time.monotonic()-start,3),'stdout':stdout}
dest.write_text(json.dumps(out,indent=2)+'\n');print(kind,out['seconds'],exit,stdout[-300:]);sys.exit(exit)
