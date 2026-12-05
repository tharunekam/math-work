from pathlib import Path
import os,subprocess,sys,time
D=Path(__file__).resolve().parent
R=D.parents[3]
lean=R/'checker-env/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'
paths=[D, R/'ap-work/smallbank/build',R/'ap-work/adaptive/beyond48',R/'ap-work/adaptive/Compact32',R/'ap-work/adaptive',R/'ap-work/cert',R/'ap-work/window/check',R/'ap-work']
env=os.environ|{'LEAN_PATH':':'.join(map(str,paths))}
from emit import generate
def one(m):
 p=D/(m+'.lean');o=p.with_suffix('.olean');stage=p.with_suffix('.stage');log=p.with_suffix('.log')
 if o.exists() and o.stat().st_size and o.stat().st_mtime>=p.stat().st_mtime:return
 start=time.monotonic()
 with log.open('w') as f:r=subprocess.run([str(lean),'-j1','-o',str(stage),p.name],cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=400)
 if r.returncode or not stage.exists() or not stage.stat().st_size:raise RuntimeError((m,r.returncode,log.read_text()[-1600:]))
 stage.replace(o);print(m,round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':
 one('PlateauBase')
 for s in sys.argv[1:]:
  for m in generate(int(s),D):one(m)
