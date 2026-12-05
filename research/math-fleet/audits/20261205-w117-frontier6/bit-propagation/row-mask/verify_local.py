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
 log=stage/(m+'.stdout')
 with log.open('wb') as out:
  pr=subprocess.Popen(cmd,cwd=stage,env=env,stdout=out,stderr=subprocess.STDOUT);peak=0;cap=int(os.environ.get('W117_LOCAL_KIB','700000'));timelimit=int(os.environ.get('W117_LOCAL_SECONDS','240'));stop=None
  while pr.poll() is None:
   try:
    stat=Path(f'/proc/{pr.pid}/status').read_text().splitlines(); rss=int(next(l for l in stat if l.startswith('VmRSS:')).split()[1]);peak=max(peak,rss);usage=Path(f'/proc/{pr.pid}/stat').read_text().split();elapsed=time.monotonic()-st
    (stage/(m+'.running.json')).write_text(json.dumps(dict(seconds=round(elapsed,3),rss_kib=rss,peak_kib=peak,user_ticks=usage[13],system_ticks=usage[14],major_faults=usage[11]))+'\n')
    if rss>cap:stop='local RSS cutoff'
    if elapsed>timelimit:stop='local elapsed budget'
    if stop:pr.terminate()
   except (OSError,StopIteration):pass
   time.sleep(0.35)
 report=dict(module=m,lean=subprocess.check_output([lean,'--version']).decode().strip(),cmd=cmd,source_sha256=digest(p),exit=pr.returncode,elapsed_s=round(time.monotonic()-st,4),peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,sampled_peak_kib=peak,local_stop=stop,stdout=log.read_text())
 if pr.returncode==0:report['olean_sha256']=digest(stage/(m+'.olean'))
 raw=json.dumps(report,indent=2)+'\n';(stage/(m+'-receipt.json')).write_text(raw); (folder/(m+'-receipt.json')).write_text(raw); print(raw,flush=True)
 if pr.returncode:sys.exit(pr.returncode)
