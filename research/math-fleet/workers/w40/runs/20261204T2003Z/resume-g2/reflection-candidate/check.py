"""Compile one exact generated source on the pinned Lean runtime and save its receipt."""
from pathlib import Path
import argparse,hashlib,json,os,resource,shutil,subprocess,time
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('lean',type=Path);p.add_argument('source',type=Path);p.add_argument('work',type=Path);p.add_argument('receipt',type=Path);p.add_argument('--scope',required=True)
    a=p.parse_args();wd=a.work.resolve();wd.mkdir(exist_ok=True,parents=True);src=wd/a.source.name
    if src.resolve()!=a.source.resolve():shutil.copyfile(a.source,src)
    obj=src.with_suffix('.olean');cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',obj.name,src.name]
    start=time.monotonic()
    r=subprocess.run(cmd,cwd=wd,capture_output=True,text=True)
    d=dict(scope=a.scope,version=subprocess.check_output([a.lean.resolve(),'--version'],text=True).strip(),command=cmd,
           lean_path=os.environ.get('LEAN_PATH',''),source_bytes=src.stat().st_size,source_sha256=digest(src),
           exit=r.returncode,seconds=round(time.monotonic()-start,3),peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
           stdout=r.stdout,stderr=r.stderr)
    if not r.returncode:d['olean_sha256']=digest(obj)
    a.receipt.write_text(json.dumps(d,indent=2)+'\n');print(r.returncode,d['seconds'],d['peak_rss_kib'],r.stdout[:700],r.stderr[:200],flush=True)
    raise SystemExit(r.returncode)
if __name__=='__main__':main()
