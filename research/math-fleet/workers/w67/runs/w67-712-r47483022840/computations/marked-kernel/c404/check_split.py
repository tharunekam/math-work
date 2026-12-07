from datetime import datetime,timezone
from hashlib import sha1,sha256
from pathlib import Path
import subprocess,os,json,sys
d=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve();env=dict(os.environ,LEAN_PATH=str(d/'build'))
version=subprocess.run([exe,'--version'],check=True,capture_output=True,text=True).stdout.strip()
rev=subprocess.run([exe,'--githash'],check=True,capture_output=True,text=True).stdout.strip()
assert rev=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def signed(path):
    try:
        return json.loads(path.read_text())
    except (FileNotFoundError,json.JSONDecodeError):
        return {}
plans=json.loads((d/'split-plan.json').read_text())
checked=set()
for mod in plans:
    if not mod.endswith('.All'):
        continue
    group=mod.rsplit('.',1)[0]
    members=[m for m in plans if m.startswith(group+'.')]
    if all(signed(d/'receipts'/Path(*m.split('.')).with_suffix('.json')).get('exit_status')==0 and
           signed(d/'receipts'/Path(*m.split('.')).with_suffix('.json')).get('source_git_blob')==
           blob(d/'src'/Path(*m.split('.')).with_suffix('.lean')) for m in members):
        checked.add(group)
for mod in plans:
    if mod.rsplit('.',1)[0] in checked:continue
    part=Path(*mod.split('.'));source=(d/'src'/part).with_suffix('.lean');output=(d/'build'/part).with_suffix('.olean')
    rcp=d/'receipts'/part.with_suffix('.json');rcp.parent.mkdir(exist_ok=True,parents=True)
    if rcp.is_file():
        old=signed(rcp)
        if old.get('source_git_blob')==blob(source) and old.get('exit_status')==0 and output.is_file():continue
    cmd=list(map(str,[exe,'-j','1','-R',d/'src','-o',output,source]))
    start=datetime.now(timezone.utc).isoformat()
    r=subprocess.run(cmd,env=env,capture_output=True,text=True)
    result=dict(module=mod,source_git_blob=blob(source),lean_version=version,lean_git=rev,
                compiler_sha256=sha256(exe.read_bytes()).hexdigest(),command=cmd,LEAN_PATH=env['LEAN_PATH'],
                started_at=start,finished_at=datetime.now(timezone.utc).isoformat(),stdout=r.stdout,stderr=r.stderr,exit_status=r.returncode)
    rcp.write_text(json.dumps(result,indent=2)+'\n')
    print(mod,r.returncode,r.stdout.strip()[:200],r.stderr.strip()[:200],flush=True)
    if r.returncode:sys.exit(r.returncode)
    if mod.endswith('.All'):
        for artifact in output.parent.glob('*.olean'):
            if artifact!=output:artifact.unlink()
