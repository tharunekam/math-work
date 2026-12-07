from pathlib import Path
from hashlib import sha1,sha256
import json,subprocess,sys,os
root=Path(__file__).resolve().parent;exe=Path(sys.argv[1]).resolve()
def blob(p):
    b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
version=subprocess.check_output([exe,'--version'],text=True).strip()
rev=subprocess.check_output([exe,'--githash'],text=True).strip();assert rev=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
build=root/'verified';build.mkdir(exist_ok=True);env=dict(os.environ,LEAN_PATH=str(build))
receipts=[]
for mod in ['BinaryCubic','PolarCell','Forms']:
    src=root/(mod+'.lean');dest=build/(mod+'.olean');path=root/(mod+'.receipt.json')
    cmd=list(map(str,[exe,'-j','1','-R',root,'-o',dest,src]))
    r=subprocess.run(cmd,text=True,capture_output=True,env=env)
    receipt=dict(lean_git=rev,lean_version=version,compiler_sha256=sha256(exe.read_bytes()).hexdigest(),source_git_blob=blob(src),command=cmd,LEAN_PATH=str(build),exit_status=r.returncode,stdout=r.stdout,stderr=r.stderr)
    path.write_text(json.dumps(receipt,indent=2)+'\n');print(mod,r.returncode,flush=True)
    assert r.returncode==0 and not r.stderr and 'sorryAx' not in r.stdout and 'warning:' not in r.stdout and '[propext, Quot.sound]' in r.stdout
    receipts.append(receipt)
(root/'kernel-receipt.json').write_text(json.dumps(receipts,indent=2)+'\n')
