"""Backward-slice a large original positive-RUP tape without materializing its hint graph in RAM."""
from pathlib import Path
from array import array
import gzip,hashlib,json,mmap,os,shutil,subprocess,sys,tempfile
root=Path(__file__).resolve().parent
formula,cover,roster,census,binary,reference,out=map(Path,sys.argv[1:8]);tapes=list(map(Path,sys.argv[8:]));R=21602
fields=json.loads(reference.read_bytes());guards=json.loads(roster.read_bytes());impact=json.loads(census.read_bytes())
targets=[(i,None,guards[i])for i in impact['added']]+[(i,x,guards[i]+[-x])for i,ls in impact['units']for x in ls];assert targets and len(guards)==2191
def sha(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
assert sha(formula)==fields['original_sha256'];co=cover.read_bytes();assert hashlib.sha1(b'blob '+str(len(co)).encode()+bytes(1)+co).hexdigest()==fields['canonical_guard_git']
with tempfile.TemporaryDirectory(dir='/dev/shm')as td:
 d=Path(td);basis=d/'basis';extra=d/'extra'
 with basis.open('wb')as f:
  for p in tapes:
   with (gzip.open(p,'rb') if p.name.endswith('.gz') else p.open('rb'))as g:shutil.copyfileobj(g,f,1024*1024)
 (d/'targets').write_text(''.join(' '.join(map(str,[k,*q,0]))+'\n'for k,(_,_,q)in enumerate(targets)))
 ret=subprocess.run([str(binary.resolve()),str(formula.resolve()),str(basis),str(d/'targets'),str(extra),'2'],capture_output=True,text=True,check=True)
 rr=[list(map(int,l.split()))for l in ret.stdout.splitlines()];assert len(rr)==len(targets) and all(x[1:3]==[1,1]for x in rr)
 with basis.open('ab')as f,extra.open('rb')as g:shutil.copyfileobj(g,f)
 chosen=[-1]*len(targets);inv=[set(-l for l in q)for i,x,q in targets];pending=set(range(len(targets)));offsets=array('I',[0])
 with basis.open('rb')as gf:
  tape=mmap.mmap(gf.fileno(),0,access=mmap.ACCESS_READ)
  for k,l in enumerate(iter(tape.readline,b'')):
   offsets.append(tape.tell())
   if not pending:continue
   end=l.find(b' 0 ');assert end>=0
   c=tuple(map(int,l[:end].split()))
   for j in list(pending):
    if all(x in inv[j]for x in c):chosen[j]=k;pending.remove(j)
  assert not pending
  def part(i):
   line=tape[offsets[i]:offsets[i+1]];a,b=line.split(b' 0 ',1);return tuple(map(int,a.split())),tuple(map(int,b.split()[:-1]))
  stack=chosen[:];needed=set()
  while stack:
   i=stack.pop()
   if i in needed:continue
   needed.add(i);_,h=part(i);stack.extend(j-R-1 for j in h if j>R)
  order=sorted(needed);remap={k:R+j+1 for j,k in enumerate(order)}
  meta=dict(original_rows=R,original_sha256=fields['original_sha256'],original_git=fields['original_git'],canonical_guard_git=fields['canonical_guard_git'],canonical_worker=fields['canonical_worker'],basis='Only original and earlier positive RUP clauses',targets=[dict(canonical_id=i,proved_literal=x,clause_id=remap[k])for (i,x,_),k in zip(targets,chosen)])
  nh=0;db=[tuple(map(int,l.split()[:-1])) for l in formula.read_text().splitlines()[1:]];assert len(db)==R
  with out.open('w')as fo:
   fo.write(json.dumps(meta)[:-1]+',"steps":[\n')
   for n,i in enumerate(order):
    c,h=part(i);hs=[j if j<=R else remap[j-R-1]for j in h];nh+=len(hs)
    # Independent forward certificate checker; every hint must be exactly unit or the terminal contradiction.
    falsified=set(c);assert len(falsified)==len(c) and not falsified.intersection(-x for x in c)
    for j,k in enumerate(hs):
     assert 0<k<=len(db);row=db[k-1];assert all(-x not in falsified for x in row);un=[x for x in row if x not in falsified]
     if not un:assert j==len(hs)-1;break
     assert len(un)==1 and j+1<len(hs);falsified.add(-un[0])
    else:raise ValueError('Missing source conflict')
    db.append(c);fo.write(json.dumps([c,hs],separators=(',',':'))+(',\n'if n+1<len(order) else'\n'))
   fo.write('],"step_count":'+str(len(order))+',"hints":'+str(nh)+'}\n')
  assert all(all(x in inv[j]for x in db[remap[k]-1])for j,k in enumerate(chosen))
  print(json.dumps(dict(steps=len(order),positive_hints=nh,guard_exclusions=len(impact['added']),conditional_units=sum(len(v)for _,v in impact['units']),bytes=out.stat().st_size,sha256=sha(out))),flush=True)
