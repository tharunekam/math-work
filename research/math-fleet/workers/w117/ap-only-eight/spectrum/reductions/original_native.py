"""Bounded W02 AP-ordinal proof search for useful strict subsets of the original eight."""
from pathlib import Path
from hashlib import sha256
import gzip,json,subprocess,resource,time,argparse,hashlib
p=argparse.ArgumentParser()
p.add_argument('formula',type=Path);p.add_argument('prospective',type=Path);p.add_argument('executable',type=Path);p.add_argument('output',type=Path);p.add_argument('--seconds',type=int,default=14);p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=13)
args=p.parse_args(); data=args.formula.read_bytes()
sha=lambda b:sha256(b).hexdigest()
assert sha(data)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[tuple(map(int,l.split()[:-1])) for l in data.decode().splitlines()[1:]]
edges=[tuple(v-1 for v in r) for r in rows if all(l>0 for l in r)];assert len(edges)==2279
forb=[tuple(-v-1 for v in r) for r in rows if all(l<0 for l in r)]
unit=0;pair=[0]*278;tri=[[0]*278 for _ in range(278)]
for a in forb:
 if len(a)==1:unit|=1<<a[0]
 elif len(a)==2:pair[a[0]]|=1<<a[1];pair[a[1]]|=1<<a[0]
 else:
  assert len(a)==3
  for i in range(3):
   for j in range(3):
    if i!=j:tri[a[i]][a[j]]|=1<<a[3-i-j]
masks=[sum(1<<v for v in e) for e in edges]
def replay(raw,guard):
 w=memoryview(raw).cast('H');cur=forced=branch=leaves=0
 def put(rs,bs,x):
  assert not (bs>>x&1);bs|=pair[x]
  for y in rs:bs|=tri[x][y]
  return (x,)+rs,bs
 def walk(rs,rm,bs):
  nonlocal cur,forced,branch,leaves
  i=w[cur]-1;cur+=1;assert 0<=i<len(edges) and masks[i]&rm==0;n=0
  for x in edges[i]:
   if bs>>x&1:continue
   new,b=put(rs,bs,x);walk(new,rm|(1<<x),b);bs|=1<<x;n+=1
  if n==0:leaves+=1
  elif n==1:forced+=1
  else:branch+=1
 rs=();bs=unit
 for v in guard:rs,bs=put(rs,bs,v-1)
 walk(rs,sum(1<<v for v in rs),bs);assert cur==len(w)
 return dict(nodes=cur,true_conflicts=leaves,multiway_resolutions=branch,single_red_inferences=forced)
def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))

candidates=json.loads(args.prospective.read_bytes())['candidates']
ordered=[c for c in candidates if len(c['row'])==6][:2] + [c for c in candidates if len(c['row'])==5][:3]+[c for c in candidates if len(c['row'])==6][2:]
dest=args.output.resolve();dest.mkdir(exist_ok=True,parents=True);exe=args.executable.resolve();formula=args.formula.resolve()
for m in ordered[args.start:args.start+args.count]:
 q=m['row'];token='-'.join(map(str,q));out=dest/(token+'.json')
 if out.exists():continue
 guard=dest/(token+'.cube');guard.write_text(' '.join(map(str,q))+'\n')
 start=time.monotonic();res=subprocess.run([str(exe),str(formula),str(args.seconds),'cube',str(guard)],cwd=dest,text=True,capture_output=True,preexec_fn=no_core)
 info=dict(seed_dimacs=q,formula_sha256=sha(data),positive_edges=len(edges),exit=res.returncode,stdout=res.stdout[-1100:],stderr=res.stderr[-800:],time_limit=args.seconds,elapsed=round(time.monotonic()-start,3))
 if res.returncode==20:
  raw=(dest/'hitting-certificate.bin').read_bytes()
  info['proof']=replay(raw,q);gz=gzip.compress(raw,6,mtime=0);(dest/(token+'.u16.gz')).write_bytes(gz);info.update(raw_sha256=sha(raw),gz_sha256=sha(gz))
 elif res.returncode==10:
  r=set(map(int,next(x for x in res.stdout.splitlines() if x.startswith('model red')).split()[2:]));assert set(q)<=r and all(any((abs(v) in r)==(v>0) for v in c) for c in rows);info['satisfying_red_one_based']=sorted(r)
 out.write_text(json.dumps(info,indent=2)+'\n');print(q,res.returncode,info.get('proof',{}),flush=True)
