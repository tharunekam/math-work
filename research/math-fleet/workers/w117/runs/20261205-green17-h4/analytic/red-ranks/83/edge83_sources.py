"""Translate one strict positive-hint refutation into direct ordinary proofs from the finite interval's original three- and seventeen-term progressions."""
from pathlib import Path
import sys,json,hashlib
from itertools import chain
n,t,offset,stride,size=map(int,sys.argv[1:6]);data,out=map(Path,sys.argv[6:8]);out.mkdir(exist_ok=True,parents=True)
patterns=[[15,32,37,51,66],[15,32,37,53,66],[15,32,43,53,66],[15,32,43,57,66],[16,25,39,50,67],[16,29,39,50,67],[16,29,45,50,67],[16,31,45,50,67]]
ident=f'S{stride}O{offset}T{t}'
stem=data/(f'edge83-{n}-{t}-{stride}' if offset==0 and stride==1 else f'edge83-offset{offset}-{n}-{t}-{stride}')
shape=list(reversed(patterns[t]));lit='['+','.join(map(str,shape))+']'
rows=[];refs={}
for d in range(1,(n-1)//2+1):
 for a in range(n-2*d):
  rows.append((-(a+1),-(a+d+1),-(a+2*d+1)));refs[len(rows)]=f'm.free {a} {d} (by decide) (by decide)'
for d in range(1,(n-1)//16+1):
 for a in range(n-16*d):
  rows.append(tuple(a+k*d+1 for k in range(17)));refs[len(rows)]=f'no_blue f m {a} {d} (by decide) (by decide)'
for i in range(83):
 pos=i in shape;rows.append(((offset+stride*i+1)*(1 if pos else -1),))
 refs[len(rows)]=f'fixed{"True" if pos else "False"} m {i} (by decide) (by decide)'
with stem.with_suffix('.cnf').open() as f:
 assert next(f).strip()==f'p cnf {n} {len(rows)}'
 assert rows==[tuple(map(int,line.split()[:-1])) for line in f]
db=dict(enumerate(rows,1));proof=[]
for line in stem.with_suffix('.trim.lrat').read_text().splitlines():
 xs=list(map(int,line.split()));g=xs[0];i=xs.index(0,1);db[g]=tuple(xs[1:i]);proof.append((g,xs[i+1:-1]));assert xs[-1]==0
assert not db[proof[-1][0]]
def term(lit):
 return f'f {abs(lit)-1}={"false" if lit>0 else "true"}'
def save(name,lines):
 raw=('\n'.join(lines)+'\n').encode();(out/(name+'.lean')).write_bytes(raw)
 return {'name':name,'size':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
previous='Edge83Rules';manifest=[];ns=f'Green17Edge83.{ident}'
for a in range(0,len(proof),size):
 batch=proof[a:a+size];name=f'E83{ident}P{a//size:03}'
 lines=[f'import {previous}','',f'namespace {ns}','set_option maxRecDepth 20000','set_option maxHeartbeats 0','']
 for g,hs in batch:
  c=db[g];args=[f'a{i}' for i in range(len(c))];known={abs(l):(l<0,v) for l,v in zip(c,args)}
  lines.append(f'theorem d{g} (f : Nat → Bool) (m : Model {n} {offset} {stride} {lit} f) : '+' → '.join([term(l) for l in c]+['False'])+' := by')
  if args:lines.append('  intro '+' '.join(args))
  for i,h in enumerate(hs):
   rr=db[h];missing=[];sup=[]
   for l in rr:
    if abs(l) in known:
     b,v=known[abs(l)];assert b!=(l>0);sup.append(v)
    else:missing.append(l);sup.append('branch')
   assert len(missing)<=1
   rhs=refs.get(h,f'd{h} f m')+' '+' '.join(sup)
   if not missing:
    assert i==len(hs)-1;lines.append('  exact '+rhs)
   else:
    l=missing[0];v=f'p{i}';bit='true' if l>0 else 'false';known[abs(l)]=(l>0,v)
    lines.append(f'  have {v} : f {abs(l)-1}={bit} := force{bit.title()} _ (fun branch => {rhs})')
  lines.append('')
 lines+=['#print axioms d'+str(batch[-1][0]),f'end {ns}'];p=save(name,lines);p.update(steps=len(batch),hints=sum(len(x[1]) for x in batch));manifest.append(p);previous=name
root=f'Edge83Root{ident}'
m=save(root,[f'import {previous}',f'namespace {ns}',f'theorem no_model (f : Nat → Bool) (m : Model {n} {offset} {stride} {lit} f) : False := d{proof[-1][0]} f m','#print axioms no_model',f'end {ns}']);manifest.append(m)
(out/f'edge83-{ident}-sources.json').write_text(json.dumps({'width':n,'shape':t,'steps':len(proof),'hints':sum(len(h) for _,h in proof),'input_sha256':hashlib.sha256(stem.with_suffix('.cnf').read_bytes()).hexdigest(),'lrat_sha256':hashlib.sha256(stem.with_suffix('.trim.lrat').read_bytes()).hexdigest(),'modules':manifest},indent=2)+'\n')
print(t,len(proof),sum(v['size'] for v in manifest),len(manifest))
