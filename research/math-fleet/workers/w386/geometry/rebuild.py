"""Rebuild the two order-support lemmas on the same W40 finite coloring definitions."""
import os,sys,hashlib,json,subprocess,time
from pathlib import Path
q=Path(__file__).resolve().parent
lean=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else (q.parents[2]/'checker-runtime/lean/bin/lean').resolve()
env={**os.environ,'LEAN_PATH':str(q)}; digest=lambda b:hashlib.sha256(b).hexdigest()
receipt={'lean':subprocess.check_output([lean,'--version'],text=True).strip(),'modules':{}}
for mod in ('W40Prefix','OrderIdeals','AnchorTypes','Symmetry'):
 p=q/(mod+'.lean');o=q/(mod+'.olean');t=time.monotonic();z=subprocess.run([lean,'-j1','-M','1000','-o',o.name,p.name],cwd=q,env=env,capture_output=True,text=True);receipt['modules'][mod]={'source_sha256':digest(p.read_bytes()),'olean_sha256':digest(o.read_bytes()) if not z.returncode else None,'exit':z.returncode,'stdout':z.stdout,'stderr':z.stderr,'elapsed_seconds':round(time.monotonic()-t,3)}; assert z.returncode==0,(mod,z.stdout,z.stderr)
(q/'kernel-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt['lean']);print(receipt['modules']['OrderIdeals']['stdout']);print(receipt['modules']['AnchorTypes']['stdout'])

