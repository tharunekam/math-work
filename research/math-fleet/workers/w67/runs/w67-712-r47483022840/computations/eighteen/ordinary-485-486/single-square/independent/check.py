from pathlib import Path
from hashlib import sha1
import subprocess,sys,json
r=Path(__file__).resolve().parent
files=[str(Path(s).resolve())for s in sys.argv[1:]]
def blob(p):
 b=p.read_bytes();return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
records=[]
for f,args in [('replay.py',files),('blocks.py',[])]:
 src=r/f;cmd=[sys.executable,str(src),*args];p=subprocess.run(cmd,capture_output=True,text=True)
 assert p.returncode==0 and not p.stderr,(p.returncode,p.stderr)
 records.append(dict(source_git_blob=blob(src),command=cmd,stdout=p.stdout,stderr=p.stderr,exit_status=p.returncode))
q=r/'final-receipt.json';q.write_text(json.dumps(records,indent=2)+'\n')
paths=['README.md','replay.py','blocks.py','check.py','final-receipt.json']
m=r/'packet.json';m.write_text(json.dumps([dict(path=f,local=str((r/f).relative_to(Path.cwd())),sha=blob(r/f))for f in paths],indent=2)+'\n')
print(blob(m),blob(q))
