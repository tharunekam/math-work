"""Join ascending original-AP branches after their shared forced-red prefix; verify the entire canonical result."""
from array import array
from pathlib import Path
import gzip,hashlib,json,sys
from original_ap_replay import verifier
here=Path(__file__).resolve().parent;root=next(p for p in here.parents if (p/'input/inputs/formula.cnf').is_file())
raw=(root/'input/inputs/formula.cnf').read_bytes();sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(raw)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[tuple(map(int,l.split()[:-1]))for l in raw.decode().splitlines()[1:]]
pos=[r for r in rows if r[0]>0];masks=[sum(1<<(v-1)for v in r)for r in pos];tri=[[0]*278 for _ in range(278)];pair=[0]*278;unit=0
for c in rows:
 if c[0]>0:continue
 a=[-x-1 for x in c]
 if len(a)==1:unit|=1<<a[0]
 elif len(a)==2:pair[a[0]]|=1<<a[1];pair[a[1]]|=1<<a[0]
 else:
  for i in range(3):
   for j in range(3):
    if i!=j:tri[a[i]][a[j]]|=1<<a[3-i-j]
class State:
 def __init__(self,g):
  self.blue=unit;self.red=0;self.history=[]
  for v in g:
   if v<0:self.blue|=1<<(-v-1)
  for v in g:
   if v>0:self.paint(v)
 def paint(self,x):
  x-=1;assert not ((self.red|self.blue)>>x&1);self.blue|=pair[x]
  for u in self.history:self.blue|=tri[x][u]
  self.history.append(x);self.red|=1<<x
 def clone(self):
  s=State([]);s.blue=self.blue;s.red=self.red;s.history=self.history.copy();return s
 def options(self,e):return [x for x in pos[e] if not (self.blue>>(x-1)&1)]
def join(g,branches):
 s=State(g);out=array('H');cuts=[];root_units=[]
 while True:
  for i,m in enumerate(masks):
   if m&s.red:continue
   v=s.options(i);assert v
   if len(v)==1:out.append(i+1);root_units.append(i+1);s.paint(v[0]);break
  else:break
 alts=sorted(branches);root_edge=next(i for i,m in enumerate(masks) if not m&s.red and s.options(i)==alts);out.append(root_edge+1)
 for k,x in enumerate(alts):
  previous=alts[:k];old=State(g+[-v for v in previous]+[x]);new=s.clone();new.paint(x);w=branches[x];cursor=skip=0
  while cursor<len(w):
   e=w[cursor]-1;assert not old.red&masks[e];options=old.options(e)
   if len(options)!=1:break
   v=options[0]
   if new.red&masks[e]:assert (new.red>>(v-1))&1;skip+=1
   else:assert new.options(e)==[v];out.append(e+1);new.paint(v)
   old.paint(v);cursor+=1
  assert (old.red,old.blue)==(new.red,new.blue),(x,'non-equal state');out.extend(w[cursor:]);s.blue|=1<<(x-1)
  cuts.append(dict(red=x,prefix_words=cursor,already_forced=skip,original_words=len(w)))
 return out,dict(root_edge=root_edge+1,forced_original_ordinals=root_units,choices=cuts)
if __name__=='__main__':
 rd=here.parent/'regional-new-1202-1211';gpath=here.parents[1]/'historical-six/projected-units/catalogue14/secondary/source-guards.json.gz';g=json.loads(gzip.decompress(gpath.read_bytes()))[1211];assert sys.byteorder=='little'
 branches={};hs=[]
 for x,digest in [(220,'6443f6a03da5731e25d0d51b8d173a7341ffbe1b'),(222,'66ece4cff51c1fcdf8370d5c377f99939d23e2ea')]:
  b=(rd/f'case1211-red{x}.u16').read_bytes();assert hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()==digest;ls=array('H');ls.frombytes(b);branches[x]=ls;hs.append(digest)
 full,meta=join(g,branches);b=full.tobytes();checked=verifier(raw)(b,g);out=here/'joined';out.mkdir(exist_ok=True);(out/'case1211.u16.gz').write_bytes(gzip.compress(b,6,mtime=0));meta.update(id=1211,guard=g,raw_sha256=sha(b),source_blobs=hs,replay=checked)
 (out/'case1211.json').write_text(json.dumps(meta,indent=2)+'\n');print(meta,flush=True)
