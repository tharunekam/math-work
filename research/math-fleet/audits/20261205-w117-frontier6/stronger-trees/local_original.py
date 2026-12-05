"""One source-bound adapter compile with a shared-memory floor on this shared worker."""
from pathlib import Path
import hashlib,json,os,subprocess,tempfile,time
D=Path(__file__).resolve().parent;R=D.parent;floor=2300000;limit=3900000;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
fc=Path('/workspace/scratch/09373218be96/lean-audit/fc');lean=fc.parent/'installed-lean-4.33.1/bin/lean'
assert subprocess.check_output(['git','-C',str(fc),'rev-parse','HEAD']).decode().strip()=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert subprocess.check_output(['git','-C',str(fc/'.lake/packages/mathlib'),'rev-parse','HEAD']).decode().strip()=='0df444a360eaa60ab8c11dca51a86af692955474'
deps={R/'kernel/KernelBridge.olean':'1818330f7b47f09acad552fdeab9356fe8306fb8b86b42e1fae7add6e8f5555a',R/'kernel/ResidualCases.olean':'7e304592916f8c19c96f3dd2da29758605be1f7df360d2a8b03c0d1b9e7afb2f',R/'kernel/SparseCore.olean':'ee138c49e1077fca64b3f0d1b4a4ddab7bd33533a91e3620bda2061f4bbc8d7c',R/'fast-propagation/F6Geometry.olean':'33ff541db786b58034324cce08c98bf7948a3e3b03291399a2ad223e47e11049'}
assert all(sha(p)==h for p,h in deps.items())
paths=[D,R/'kernel',R/'fast-propagation',fc/'.lake/build/lib/lean']+[d/'.lake/build/lib/lean' for d in sorted((fc/'.lake/packages').iterdir())]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)));m='F6OriginalModel';cmd=[str(lean),'-j1','-o',m+'.olean',m+'.lean'];tm=time.monotonic();reason=None;peak=0
with (D/(m+'.local.log')).open('wb') as out:
 p=subprocess.Popen(cmd,cwd=D,env=env,stdout=out,stderr=subprocess.STDOUT)
 while p.poll() is None:
  try:
   status=Path(f'/proc/{p.pid}/status').read_text().splitlines();rss=int(next(l for l in status if l.startswith('VmRSS:')).split()[1]);peak=max(peak,rss)
   avail=int(next(l for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')).split()[1]);stats={'seconds':round(time.monotonic()-tm,3),'rss':rss,'peak':peak,'shared_available':avail}
   (D/'adapter-current.json').write_text(json.dumps(stats)+'\n')
   if rss>limit or avail<floor or time.monotonic()-tm>180:
    reason='local resource floor';p.terminate()
  except (OSError,StopIteration):pass
  time.sleep(.3)
o=dict(source_sha256=sha(D/(m+'.lean')),cmd=cmd,lean=subprocess.check_output([str(lean),'--version']).decode().strip(),returncode=p.returncode,elapsed=round(time.monotonic()-tm,4),sampled_peak_kib=peak,optional_local_stop=reason,stdout=(D/(m+'.local.log')).read_text(),deps={p.name:h for p,h in deps.items()})
if p.returncode==0:o['object_sha256']=sha(D/(m+'.olean'))
(D/'canonical-adapter-local-receipt.json').write_text(json.dumps(o,indent=2)+'\n');print(json.dumps(o),flush=True)
