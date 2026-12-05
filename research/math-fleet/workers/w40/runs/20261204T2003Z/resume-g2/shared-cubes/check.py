"""Compile one exact named module, retain its command, version, output and object digest."""
import argparse,hashlib,json,os,shutil,subprocess,time
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
for arg in ['lean','workdir','source']:parser.add_argument(arg,type=Path)
a=parser.parse_args();src=a.source.resolve();wd=a.workdir.resolve();wd.mkdir(exist_ok=True,parents=True)
shutil.copy(src,wd/src.name);obj=wd/(src.stem+'.olean');obj.unlink(missing_ok=True)
cmd=[str(a.lean.resolve()),'-j1','-DElab.async=false','-s','131072','-o',obj.name,src.name]
start=time.perf_counter();run=subprocess.run(cmd,cwd=wd,text=True,capture_output=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
out=dict(command=cmd,lean_version=subprocess.check_output([cmd[0],'--version'],text=True).strip(),lean_path=os.environ['LEAN_PATH'],exit=run.returncode,elapsed_seconds=round(time.perf_counter()-start,3),stdout=run.stdout,stderr=run.stderr,source_sha256=sha(src),olean_sha256=sha(obj) if obj.exists() else None)
print(run.stdout+run.stderr);src.with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
if run.returncode or 'sorryAx' in run.stdout or 'warning:' in run.stdout:raise SystemExit(1)
