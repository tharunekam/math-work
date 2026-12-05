"""Use reproducible guard-specific AP tie breaking with the original native producer and genuine ordinal replay."""
from array import array
from pathlib import Path
import gzip, hashlib, json, os, resource, subprocess, sys, tempfile, time
from original_ap_replay import verifier
here=Path(__file__).resolve().parent
root=next(p for p in here.parents if (p/'input/inputs/formula.cnf').is_file())
source=(root/'input/inputs/formula.cnf').read_bytes();H=lambda b:hashlib.sha256(b).hexdigest()
assert H(source)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
request=Path(sys.argv[1]).resolve();spec=json.loads(request.read_bytes());g=spec['guard'];seconds=int(sys.argv[2]);cap=int(sys.argv[4]);result=Path(sys.argv[3]).resolve();result.mkdir(exist_ok=True,parents=True)
rows=[tuple(map(int,l.split()[:-1])) for l in source.decode().splitlines()[1:]]
ps=[r for r in rows if r[0]>0];ns=[r for r in rows if r[0]<0];assert len(ps)==2279 and len(rows)==21602
unit=0;pair=[0]*278;tr=[[0]*278 for _ in range(278)]
for row in ns:
 c=[-x-1 for x in row]
 if len(c)==1:unit|=1<<c[0]
 elif len(c)==2:
  a,b=c;pair[a]|=1<<b;pair[b]|=1<<a
 else:
  for i in range(3):
   for j in range(3):
    if i!=j:tr[c[i]][c[j]]|=1<<c[3-i-j]
rs=[v-1 for v in g if v>0];red=sum(1<<x for x in rs);blue=unit
for l in g:
 if l<0:blue|=1<<(-l-1)
prefix=[]
for x in rs:
 assert not (blue>>x&1);blue|=pair[x]
 for y in prefix:blue|=tr[x][y]
 prefix.append(x)
masks=[sum(1<<(x-1) for x in row)for row in ps];scores={}
for v in range(278):
 if (blue|red)>>v&1:continue
 rh=red|1<<v;bl=blue|pair[v]
 for x in rs:bl|=tr[v][x]
 w=0
 for mask in masks:
  if mask&rh:continue
  k=(mask&~bl).bit_count()
  if k<=3:w+=(32768,256,16,1)[k]
 scores[v]=w
def key(idx):
 sc=[scores[l-1]for l in ps[idx] if l-1 in scores]
 return (0,-min(sc),-sum(sc)/len(sc),-idx)if sc else (1,0,0,-idx)
order=sorted(range(len(ps)),key=key);perm=b'p cnf 278 21602\n'+''.join(' '.join(map(str,r))+' 0\n'for r in [*ns,*[ps[i]for i in order]]).encode();engine=Path(os.getenv('W117_ADAPTIVE_NATIVE','/workspace/scratch/3a5d334baf73/green17-chunks/ap-only/local-recovery/hit-c'))
with tempfile.TemporaryDirectory(dir='/dev/shm') as td:
 t=Path(td);f=t/'input.cnf';f.write_bytes(perm);cg=t/'guard';cg.write_text(' '.join(map(str,g))+'\n');before=time.monotonic()
 def pre():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 try:
  q=subprocess.run([str(engine),str(f),str(t/'hitting-certificate.bin'),str(cap),*map(str,g)],cwd=t,capture_output=True,text=True,preexec_fn=pre,timeout=seconds)
 except subprocess.TimeoutExpired:
  q=subprocess.CompletedProcess([],124,'','wall-time cap')
 elapsed=round(time.monotonic()-before,3);d=dict(id=spec['id'],guard=g,original_sha256=H(source),permuted_sha256=H(perm),producer_sha256=H(engine.read_bytes()),seconds=elapsed,limit_seconds=seconds,word_cap=cap,exit=q.returncode,stdout=q.stdout[-1300:],stderr=q.stderr[-500:])
 if q.returncode==20:
  b=(t/'hitting-certificate.bin').read_bytes();words=array('H');words.frombytes(b)
  if sys.byteorder!='little':words.byteswap()
  assert all(1<=x<=2279 for x in words);a=array('H',(order[x-1]+1 for x in words))
  if sys.byteorder!='little':a.byteswap()
  raw=a.tobytes();obs=verifier(source)(raw,g);d.update(raw_sha256=H(raw),replay=obs)
  if 'expected' in spec:assert d['raw_sha256']==spec['expected']and obs['nodes']==spec['expected_nodes']
  out=result/(str(spec['id'])+'.u16.gz');out.write_bytes(gzip.compress(raw,6,mtime=0));d['compressed_sha256']=H(out.read_bytes())
 (result/(str(spec['id'])+'.json')).write_text(json.dumps(d,indent=2)+'\n');print(spec['id'],d['exit'],d['seconds'],d.get('replay',{}).get('nodes'),d.get('raw_sha256'),flush=True)
