"""Run queued source files with the exact pinned standard library and native Lean frontend."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import time
from datetime import datetime,timezone

here=Path(__file__).resolve().parent
source=here.parent/'native-probe'/'release-probe.py'
spec=importlib.util.spec_from_file_location('pinned',source)
pinned=importlib.util.module_from_spec(spec)
spec.loader.exec_module(pinned)
root=here/'sysroot';root.mkdir(exist_ok=True)
fdlinks=root/'native';fdlinks.mkdir(exist_ok=True)
for old in fdlinks.iterdir():
    if old.is_symlink(): old.unlink()
p=pinned.Probe(json.loads((here.parent/'native-probe'/'native-index.json').read_bytes()),fdlinks)
elf=p.load('lean')
binary=root/'bin'/'lean'
binary.parent.mkdir(exist_ok=True)
binary.write_bytes(Path(elf).read_bytes());binary.chmod(0o755)
env=dict(os.environ,LD_LIBRARY_PATH=str(fdlinks),LEAN_SYSROOT=str(root))
def lean(args,timeout):
    return subprocess.run([str(binary),*args],env=env,pass_fds=tuple(p.fds),capture_output=True,timeout=timeout)
version=lean(['--version'],15)
assert version.returncode==0 and b'819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version.stdout and not version.stderr
print(version.stdout.decode().strip(),flush=True)
q=here/'queue';q.mkdir(exist_ok=True)
while not (q/'STOP').exists():
    items=sorted(q.glob('*.job'))
    if not items: time.sleep(.3);continue
    for item in items:
        req=json.loads(item.read_bytes());path=(here/req['file']).resolve();assert path.is_relative_to(here) and path.suffix=='.lean'
        elapsed=time.monotonic();start=datetime.now(timezone.utc).isoformat()
        opts=['-j1','-M512','-DmaxHeartbeats=8000000','-DmaxRecDepth=25000',str(path)]
        try:
            v=lean(opts,req.get('timeout',120));rc=v.returncode;stdout=v.stdout.decode();stderr=v.stderr.decode()
        except subprocess.TimeoutExpired as ex:
            rc=124;stdout=(ex.stdout or b'').decode();stderr=(ex.stderr or b'').decode()+'timeout'
        info={'started':start,'elapsed_seconds':round(time.monotonic()-elapsed,3),'version':version.stdout.decode().strip(),'command':['lean',*opts[:-1],req['file']],'file':req['file'],'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'exit_code':rc,'stdout':stdout,'stderr':stderr}
        item.with_suffix('.receipt.tmp').write_text(json.dumps(info,indent=2)+'\n')
        item.with_suffix('.receipt.tmp').replace(item.with_suffix('.receipt.json'))
        item.unlink();print(req['file'],rc,info['elapsed_seconds'],flush=True)
