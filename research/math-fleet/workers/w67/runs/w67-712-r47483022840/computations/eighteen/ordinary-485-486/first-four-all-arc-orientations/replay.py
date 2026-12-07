from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha1,sha256
from itertools import combinations
from audit import audit
import subprocess,sys,json
base=Path(__file__).resolve().parent
roster=Path(sys.argv[1]).resolve();receipt=Path(sys.argv[2]);start,stop=map(int,sys.argv[3:5])
assert 0<=start<stop<=16
def blob(p):
    data=p.read_bytes()
    return sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
assert sha256(roster.read_bytes()).hexdigest()=='7f343f5af2967787eb5a82d499597f5e7e617d7591147d4a6a42044a81b8fdc8'
def pairs_for(a,b):return [(k,i,j)for k in range(a,b)for i,j in combinations(range(18),2)]
expected=pairs_for(start,stop)
source=base/'split.cpp'
with TemporaryDirectory()as tmp:
    out=Path(tmp)/'verify'
    build=['g++','-pipe','-std=c++20','-O2',str(source),'-o',str(out)]
    c=subprocess.run(build,capture_output=True,text=True);assert c.returncode==0,(c.stdout,c.stderr)
    cmd=[str(out),str(roster),'4'];inputs=''.join('%d %d %d\n'%key for key in expected)
    r=subprocess.run(cmd,input=inputs,capture_output=True,text=True);assert r.returncode==0
stat=audit(r.stdout,r.stderr,expected)
report=dict(source_git_blob=blob(source),roster_git_blob=blob(roster),build_command=build,build_stdout=c.stdout,build_stderr=c.stderr,build_exit_status=c.returncode,command=cmd,stdin=inputs,stdout=r.stdout,stderr=r.stderr,exit_status=r.returncode,**stat)
receipt.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:stat[k]for k in ('pairs','models','exceptional_triangles','distinct_lower_forms')}))
