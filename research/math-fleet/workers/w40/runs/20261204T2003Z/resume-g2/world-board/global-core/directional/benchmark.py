"""Capture pinned Lean checks bound to their exact sources and imported native products."""
import argparse,hashlib,json,os,resource,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument('lean',type=Path);p.add_argument('cwd',type=Path);p.add_argument('receipt',type=Path);p.add_argument('name');p.add_argument('--native',action='store_true')
a=p.parse_args();shell=a.cwd;src=shell/(a.name+'.lean')
args=[str(a.lean),*( ['--run'] if a.native else ['-j1','-DElab.async=false','-s','131072','-o',a.name+'.olean']),a.name+'.lean']
t=time.monotonic();r=subprocess.run(args,cwd=shell,capture_output=True,text=True);elapsed=time.monotonic()-t;ru=resource.getrusage(resource.RUSAGE_CHILDREN)
sha=lambda s:hashlib.sha256(s.read_bytes()).hexdigest()
olean=shell/(a.name+'.olean')
receipt={'command':args,'cwd':str(shell),'lean_path':os.environ['LEAN_PATH'],'toolchain':subprocess.check_output([str(a.lean),'--version'],text=True).strip(),'source_sha256':sha(src),'exit':r.returncode,'seconds':round(elapsed,3),'peak_rss_kib':ru.ru_maxrss,'stdout':r.stdout,'stderr':r.stderr}
if r.returncode==0 and not a.native:receipt['olean_sha256']=sha(olean)
a.receipt.write_text(json.dumps(receipt,indent=2)+'\n');print(str(a.receipt),r.returncode,round(elapsed,3),ru.ru_maxrss,r.stdout[-350:],r.stderr[-350:],flush=True);raise SystemExit(r.returncode)
