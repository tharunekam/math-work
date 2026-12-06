"""Stream H12 transitions between processes; keep the source/output rosters in memory."""
import hashlib,gzip,json,os,re,subprocess,sys
from pathlib import Path
R=Path(__file__).resolve().parent
import prelude
data=prelude.cited()
def labels(n,es):return prelude.asraw([w for e in es for w in data[f's{n}e{e}']])
def filter_input(n,es):
 r=subprocess.run([str(R/'joint-filter'),str(n),'0','12'],input=labels(n,es),capture_output=True,check=True)
 return r.stdout
records=[]
def layer(n,e,source):
 with os.fdopen(os.memfd_create('hereditary-source'),'w+b') as f:
  f.write(source);f.flush();f.seek(0)
  pg=subprocess.Popen([str(R/'enumerate-stream'),str(n),str(e),str(2**64-1),'/proc/self/fd/'+str(f.fileno()),'-','-'],pass_fds=(f.fileno(),),stdout=subprocess.PIPE,stderr=subprocess.PIPE)
  ph=subprocess.Popen([str(R/'joint-filter'),str(n+1),'0','12'],stdin=pg.stdout,stdout=subprocess.PIPE,stderr=subprocess.PIPE);pg.stdout.close()
  pu=subprocess.Popen([str(R/'unique'),str(n+1)],stdin=ph.stdout,stdout=subprocess.PIPE,stderr=subprocess.PIPE);ph.stdout.close()
  out,ul=pu.communicate();gl=pg.stderr.read().decode();hl=ph.stderr.read().decode()
  assert pg.wait()==ph.wait()==pu.wait()==0
 ul=ul.decode();a=re.search(r'parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=1',gl)
 b=re.search(r'parents=(\d+) feasible=(\d+) calls=(\d+)',hl);c=re.search(r'words=(\d+) types=(\d+)',ul)
 assert a and b and c and int(a[1])==source.count(b'\n') and a[4]==b[1] and b[2]==c[1] and int(c[2])==out.count(b'\n')
 records.append(dict(n=n+1,e=e,source_digest=hashlib.sha256(source).hexdigest(),gen=gl,filter=hl,unique=ul,result=hashlib.sha256(out).hexdigest()))
 print(json.dumps(records[-1]),flush=True)
 return out
