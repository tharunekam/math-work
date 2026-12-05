"""Run this research module using the locally pinned Lean and Mathlib cache."""
from pathlib import Path
import subprocess, os, hashlib, json, time, sys
here=Path(__file__).resolve().parent
lean=Path('/home/agent/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean')
fc=Path('/tmp/math-kernel-bb/kernel/fc');pkgs=fc/'.lake/packages'
env={**os.environ,'LEAN_NUM_THREADS':'1','LEAN_PATH':':'.join([str(here),str(here.parent/'root99/hosted-prereqs/lean'),*(str(p/'.lake/build/lib/lean') for p in pkgs.iterdir() if (p/'.lake/build/lib/lean').is_dir())])}
source=here/(sys.argv[1] if len(sys.argv)>1 else 'SeedFloorSupply.lean');stem=source.stem
cmd=[str(lean),'-j1','-o',stem+'.olean',source.name];beg=time.monotonic()
with (here/(stem+'.stdout')).open('wb') as out,(here/(stem+'.stderr')).open('wb') as err:
 r=subprocess.run(cmd,cwd=here,env=env,stdout=out,stderr=err)
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
receipt={'module':source.name,'command':cmd,'source_sha256':sha(source),'exit':r.returncode,'lean':subprocess.check_output([lean,'--version'],text=True).strip(),'wall_seconds':round(time.monotonic()-beg,3),'stdout':(here/(stem+'.stdout')).read_text(),'stderr':(here/(stem+'.stderr')).read_text(),'formal_pin':subprocess.check_output(['git','-C',fc,'rev-parse','HEAD'],text=True).strip()}
if r.returncode==0:receipt['olean_sha256']=sha(here/(stem+'.olean'))
(here/(stem+'.receipt.json')).write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt),flush=True)
