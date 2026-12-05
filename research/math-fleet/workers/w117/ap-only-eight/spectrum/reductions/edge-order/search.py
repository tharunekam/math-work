"""Use guard-specific orderings of the unchanged original positive AP rows and map every certified step back."""
import argparse,array,gzip,hashlib,json,resource,subprocess,time,sys
from pathlib import Path
h=lambda b: hashlib.sha256(b).hexdigest()
p=argparse.ArgumentParser()
for s in ['formula','roots','targets','exe','independent','out']:p.add_argument(s,type=Path)
p.add_argument('--seconds',type=int,default=6);p.add_argument('--limit',type=int,default=32);p.add_argument('--start',type=int,default=0);p.add_argument('--policy',choices=['lookahead','sparse','reverse'],default='lookahead')
a=p.parse_args();formula=a.formula.resolve();exe=a.exe.resolve();checker=a.independent.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
raw=formula.read_bytes()
assert h(raw)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
roots=json.loads(a.roots.read_bytes());assert h(a.roots.read_bytes())=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
ls=raw.decode().splitlines();clauses=[tuple(map(int,l.split()[:-1])) for l in ls[1:]]
ps=[r for r in clauses if r[0]>0];ns=[r for r in clauses if r[0]<0]
assert len(ps)==2279 and len(ns)+len(ps)==21602
N=278
neg=[tuple(-x-1 for x in c) for c in ns];pair=[0]*N
third=[[0]*N for _ in range(N)]
for c in neg:
 if len(c)==2:
  u,v=c;pair[u]|=1<<v;pair[v]|=1<<u
 elif len(c)==3:
  for i in range(3):
   for j in range(3):
    if i!=j:third[c[i]][c[j]]|=1<<c[3-i-j]
def line(c):return (' '.join(map(str,c))+' 0\n').encode()
blines=[line(c) for c in ps];negative=b''.join(map(line,ns));masks=[sum(1<<(v-1) for v in c) for c in ps]
def reorder(target):
 if a.policy=='reverse':return list(range(len(ps)-1,-1,-1))
 truth=target['original_unit_closure'];rs=[x-1 for x in truth if x>0];blue=sum(1<<(-x-1) for x in truth if x<0)
 rm=sum(1<<x for x in rs);unhit=[m&~blue for m in masks if not m&rm];active=[m for m in unhit if m.bit_count()<=9]
 weights={}
 for x in range(N):
  if (blue|rm)>>x&1:continue
  blocked=pair[x]
  for y in rs:blocked|=third[x][y]
  score=0;bit=1<<x
  for m in active:
   if m&bit or not m&blocked:continue
   n=(m&~blocked).bit_count()
   score+=32768 if n==0 else 256 if n==1 else 16 if n==2 else 1 if n==3 else 0
  weights[x]=score
 def key(i):
  e=ps[i];w=[weights[v-1] for v in e if v-1 in weights]
  if not w:return (1,0,0,i)
  # Primary live width remains the producer's first criterion at every search node.
  if a.policy=='sparse':return (0,min(w),sum(w)/len(w),i)
  return (0,-min(w),-sum(w)/len(w),-i)
 return sorted(range(len(ps)),key=key)
def nosignalcore():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
targets=json.loads(a.targets.read_bytes());visited=0
for target in targets[a.start:a.start+a.limit]:
 i=target['id'];guard=target['guard'];assert roots[i]==guard
 stem=out/(str(i)+'-'+a.policy);store=Path(str(stem)+'.json')
 if store.is_file():continue
 order=reorder(target);mapping=[j+1 for j in order];assert sorted(mapping)==list(range(1,2280))
 perm=b'p cnf 278 21602\n'+negative+b''.join(blines[j] for j in order)
 fp=out/'permuted.cnf';fp.write_bytes(perm);gu=out/'guard';gu.write_text(' '.join(map(str,guard))+'\n')
 start=time.monotonic()
 q=subprocess.run([str(exe),str(fp),str(a.seconds),'cube',str(gu)],cwd=out,text=True,capture_output=True,preexec_fn=nosignalcore)
 elapsed=round(time.monotonic()-start,3)
 meta=dict(id=i,guard=guard,heuristic=a.policy,formula_sha256=h(raw),root_sha256=h(a.roots.read_bytes()),permuted_formula_sha256=h(perm),exit=q.returncode,seconds_limit=a.seconds,elapsed=elapsed,stdout=q.stdout[-1000:],stderr=q.stderr[-400:])
 if q.returncode==20:
  original=(out/'hitting-certificate.bin').read_bytes();words=array.array('H');words.frombytes(original)
  if sys.byteorder!='little':words.byteswap()
  mapped=array.array('H',(mapping[j-1] for j in words))
  if sys.byteorder!='little':mapped.byteswap()
  fixed=mapped.tobytes();bfile=out/'mapped.u16';bfile.write_bytes(fixed)
  checked=subprocess.check_output(['node',str(checker),str(formula),str(a.roots.resolve()),str(i),str(bfile)],text=True)
  z=gzip.compress(fixed,6,mtime=0);Path(str(stem)+'.u16.gz').write_bytes(z)
  meta.update(replayed=json.loads(checked),raw_sha256=h(fixed),producer_raw_sha256=h(original),gzip_sha256=h(z))
 elif q.returncode==10:
  red=set(map(int,next(l for l in q.stdout.splitlines() if l.startswith('model red')).split()[2:]));assert all((abs(v) in red)==(v>0) for v in guard) and all(any((abs(lit) in red)==(lit>0) for lit in row) for row in clauses);meta['satisfying_model']=sorted(red)
 store.write_text(json.dumps(meta,indent=2)+'\n');print(i,q.returncode,meta.get('replayed',{}).get('nodes'),flush=True)

