"""Compile one masked-tree stage with the pinned upstream Lean executable."""
from pathlib import Path
import hashlib,json,os,resource,shutil,subprocess,sys,time
folder=Path(__file__).resolve().parent
base=folder.parent
stage=Path('/tmp/w117-f6-rowmask')
stage.mkdir(exist_ok=True)
lean='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[stage,folder,base])))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for m in sys.argv[1:]:
 p=folder/(m+'.lean'); q=stage/(m+'.lean');shutil.copyfile(p,q)
 cmd=[lean,'-j1','-o',m+'.olean',m+'.lean'];st=time.monotonic()
 pr=subprocess.run(cmd,cwd=stage,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 report=dict(module=m,lean=subprocess.check_output([lean,'--version']).decode().strip(),cmd=cmd,source_sha256=digest(p),exit=pr.returncode,elapsed_s=round(time.monotonic()-st,4),peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,stdout=pr.stdout.decode())
 if pr.returncode==0:report['olean_sha256']=digest(stage/(m+'.olean'))
 raw=json.dumps(report,indent=2)+'\n';(stage/(m+'-receipt.json')).write_text(raw); (folder/(m+'-receipt.json')).write_text(raw); print(raw,flush=True)
 if pr.returncode:sys.exit(pr.returncode)
