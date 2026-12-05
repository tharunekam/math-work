"""Backslice a deletion-tolerant positive-hint LRAT file and replay every retained unit inference."""
from pathlib import Path
import hashlib,json,lzma,mmap,sys
stem=Path(sys.argv[1]);cnf=stem.with_suffix('.cnf');original=stem.with_suffix('.lrat');out=stem.with_suffix('.trim.lrat')
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for buf in iter(lambda:f.read(1048576),b''):h.update(buf)
 return {'bytes':p.stat().st_size,'sha256':h.hexdigest()}
with cnf.open() as f:
 tag,fmt,n,base=f.readline().split();assert tag=='p' and fmt=='cnf';n=int(n);base=int(base)
 db=[()] + [tuple(map(int,line.split()[:-1])) for line in f]
assert len(db)==base+1
need=set();kept=[];used=set();root=None
with original.open('rb') as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as m:
 end=len(m)
 while end>0:
  nl=m.rfind(b'\n',0,end-1)+1;line=m[nl:end].strip();end=nl
  if not line:continue
  xs=line.split()
  if len(xs)>1 and xs[1]==b'd':continue
  v=list(map(int,xs));g=v[0];i=v.index(0,1);cl=v[1:i];hs=v[i+1:-1]
  assert v[-1]==0 and g>base
  if root is None:
   if cl:continue
   root=g;need.add(g)
  if g not in need:continue
  assert hs and all(0<h<g for h in hs);need.remove(g)
  need.update(h for h in hs if h>base);used.update(h for h in hs if h<=base);kept.append(line)
assert root is not None and not need
kept.reverse();out.write_bytes(b'\n'.join(kept)+b'\n')
total=0
for line in kept:
 v=list(map(int,line.split()));g=v[0];i=v.index(0,1);cl=tuple(v[1:i]);hs=v[i+1:-1];total+=len(hs)
 assert g>=len(db);assignment={abs(l):l<0 for l in cl};assert len(assignment)==len(cl)
 for j,h in enumerate(hs):
  c=db[h];assert c is not None
  new=[]
  for l in c:
   if abs(l) in assignment:assert assignment[abs(l)]!=(l>0)
   else:new.append(l)
  if j+1==len(hs):assert not new
  else:
   assert len(new)==1;l=new[0];assignment[abs(l)]=l>0
 db.extend([None]*(g-len(db)));db.append(cl)
assert not db[root]
z=stem.with_suffix('.trim.lrat.xz');z.write_bytes(lzma.compress(out.read_bytes(),preset=3))
report={'variables':n,'clauses':base,'retained_steps':len(kept),'retained_hints':total,'used_original':len(used),'empty':root,'inputs':{p.name:digest(p) for p in [cnf,original,out,z]}}
stem.with_name(stem.name+'-verified.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
