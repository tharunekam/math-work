from pathlib import Path
from hashlib import sha1,sha256
import json,subprocess,sys
root=Path(__file__).resolve().parent
lean=Path(sys.argv[1]).resolve()
source=root/'PolarQuadratic.lean'
def blob(p):
    b=p.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
cmd=list(map(str,[lean,'-j','1','-R',root,source]))
rev=subprocess.check_output([lean,'--githash'],text=True).strip()
assert rev=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
r=subprocess.run(cmd,capture_output=True,text=True)
rcp=root/'kernel-receipt.json'
rcp.write_text(json.dumps(dict(lean_git=rev,lean_version=subprocess.check_output([lean,'--version'],text=True).strip(),compiler_sha256=sha256(lean.read_bytes()).hexdigest(),source_git_blob=blob(source),command=cmd,stdout=r.stdout,stderr=r.stderr,exit_status=r.returncode),indent=2)+'\n')
assert r.returncode==0 and not r.stderr and 'polar_quadratic' in r.stdout and 'cubic_certificate' in r.stdout and 'sorryAx' not in r.stdout
pack=root/'packet.json'
pack.write_text(json.dumps([dict(path=str(p.relative_to(root)),local=str(p.relative_to(Path.cwd())),sha=blob(p))for p in [source,Path(__file__).resolve(),rcp]],indent=2)+'\n')
print(blob(pack),blob(rcp),blob(source))
