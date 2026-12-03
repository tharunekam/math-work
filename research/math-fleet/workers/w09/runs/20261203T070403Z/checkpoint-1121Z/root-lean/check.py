"""Standalone pinned checks, with a read-only-dependency development mode."""
from pathlib import Path
import subprocess,os,json,sys,hashlib,time,datetime
here=Path(__file__).resolve().parent
rt=here.parents[1]/'lean-runtime';formal=rt/'formal'
manifest=json.loads((formal/'lake-manifest.json').read_text())
paths=[here,here.parent/'full-lean',here.parent/'uniform/lean-dev',here.parent/'uniform',here.parent/'contraction-lean',here.parent/'scalar-lean']+[formal/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in manifest['packages']]+[formal/'.lake/build/lib/lean']
src=here/sys.argv[1];stem=src.with_suffix('')
final='--final' in sys.argv
runner=rt/'run' if final else here/'dev/run-readonly'
cmd=[str(runner),'lean','-j1','-R',str(here),'-o',str(stem.with_suffix('.olean')),str(src)]
start=time.monotonic();waits=0
while True:
    tick=time.monotonic()
    p=subprocess.run(cmd,cwd=formal,env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,paths))},capture_output=True)
    elapsed=time.monotonic()-tick
    if p.returncode in (75,76) or (p.returncode==1 and elapsed>=29 and not p.stdout and not p.stderr):
        waits+=1;print('Compiler lock busy (code '+str(p.returncode)+'); retrying.',flush=True);continue
    break
log=p.stdout+p.stderr;stem.with_suffix('.log').write_bytes(log);print(log.decode(),flush=True)
receipt=dict(exit_code=p.returncode,lock_timeouts=waits,elapsed_s=round(time.monotonic()-start,3),finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),mode='standalone_final_wrapper' if final else 'standalone_readonly_dependency_development',source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),log_sha256=hashlib.sha256(log).hexdigest(),lean_version='4.33.1',mathlib='0df444a360eaa60ab8c11dca51a86af692955474',cmd=cmd)
stem.with_suffix('.check.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt),flush=True)
sys.exit(p.returncode)
