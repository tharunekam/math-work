"""Check exact W02 historical signed guards directly on the 21,602 original clauses."""
from pathlib import Path
import argparse,gzip,json,hashlib,subprocess,resource,time,array
sha=lambda b:hashlib.sha256(b).hexdigest()
p=argparse.ArgumentParser();p.add_argument('formula',type=Path);p.add_argument('roster',type=Path);p.add_argument('executable',type=Path);p.add_argument('out',type=Path);p.add_argument('ids',type=int,nargs='+');p.add_argument('--seconds',type=int,default=60)
p.add_argument('--prefix-index',type=Path,required=True)
a=p.parse_args();formula=a.formula.resolve();exe=a.executable.resolve();r=a.roster.read_bytes();f=formula.read_bytes();guards=json.loads(r);assert len(guards)==2191 and sha(f)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
targets=json.loads(a.prefix_index.read_bytes())
original=guards
for i,v in enumerate(targets):
 assert v['id']==i and v['depth']==len(v['guard'])
 assert v['descendants']==[j for j,g in enumerate(original) if g[:v['depth']]==v['guard']]
guards=[v['guard'] for v in targets]
lines=f.decode().splitlines();assert lines[0]=='p cnf 278 21602';clauses=[tuple(map(int,l.split()[:-1])) for l in lines[1:]]
edges=[tuple(x-1 for x in c) for c in clauses if all(x>0 for x in c)]
nb=[tuple(-x-1 for x in c) for c in clauses if all(x<0 for x in c)];masks=[sum(1<<x for x in e) for e in edges];start=0;pair=[0]*278;third=[[0]*278 for _ in range(278)];assert len(nb)+len(edges)==21602 and len(edges)==2279
for c in nb:
 if len(c)==1:start|=1<<c[0]
 elif len(c)==2:u,v=c;pair[u]|=1<<v;pair[v]|=1<<u
 else:
  assert len(c)==3 and len(set(c))==3
  for i in range(3):
   for j in range(3):
    if i!=j:third[c[i]][c[j]]|=1<<c[3-i-j]
def replay(raw,guard):
 words=array.array('H');words.frombytes(raw)
 import sys
 if sys.byteorder!='little':words.byteswap()
 i=b=f=k=0
 def put(reds,blue,x):
  assert not blue>>x&1
  blue|=pair[x]
  for y in reds:blue|=third[x][y]
  return (x,)+reds,blue
 def visit(reds,redmask,blue):
  nonlocal i,b,f,k
  e=words[i]-1;i+=1;assert 0<=e<len(edges) and not masks[e]&redmask
  n=0
  for x in edges[e]:
   if blue>>x&1:continue
   rr,bb=put(reds,blue,x);visit(rr,redmask|1<<x,bb);blue|=1<<x;n+=1
  if not n:k+=1
  elif n==1:f+=1
  else:b+=1
 blue=start
 for lit in guard:
  if lit<0:blue|=1<<(-lit-1)
 reds=()
 for lit in guard:
  if lit>0:reds,blue=put(reds,blue,lit-1)
 visit(reds,sum(1<<x for x in reds),blue);assert i==len(words)
 return dict(nodes=i,conflicts=k,branch=b,forced=f)
def protect():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
dst=a.out.resolve();dst.mkdir(exist_ok=True,parents=True)
for key in a.ids:
 g=guards[key];assert len(g)==len(set(map(abs,g)))
 out=dst/(str(key)+'.json')
 if out.is_file() and json.loads(out.read_bytes())['exit']==20:continue
 (dst/'guard').write_text(' '.join(map(str,g))+'\n');t=time.monotonic()
 q=subprocess.run([str(exe),str(formula),str(a.seconds),'cube','guard'],cwd=dst,text=True,capture_output=True,preexec_fn=protect)
 result=dict(prefix_id=key,canonical_descendants=targets[key]['descendants'],target_list_sha256=sha(a.prefix_index.read_bytes()),guard=g,formula_sha256=sha(f),roster_sha256=sha(r),producer_binary_sha256=sha(exe.read_bytes()),command=['hit','formula.cnf',str(a.seconds),'cube','guard'],exit=q.returncode,stdout=q.stdout[-1200:],stderr=q.stderr[-500:],elapsed=round(time.monotonic()-t,3))
 if q.returncode==20:
  raw=(dst/'hitting-certificate.bin').read_bytes();result['checked']=replay(raw,g);z=gzip.compress(raw,6,mtime=0);(dst/(str(key)+'.u16.gz')).write_bytes(z);result.update(raw_sha256=sha(raw),gzip_sha256=sha(z))
 elif q.returncode==10:
  red=set(map(int,next(x for x in q.stdout.splitlines() if x.startswith('model red')).split()[2:]));assert all((abs(x) in red)==(x>0) for x in g) and all(any((abs(v) in red)==(v>0) for v in c) for c in clauses);result['satisfying_red']=sorted(red)
 out.write_text(json.dumps(result,indent=2)+'\n');print(key,q.returncode,result.get('checked'),flush=True)
