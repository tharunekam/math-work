"""Extract and independently verify a compact positive-RUP certificate for source-guard consequences."""
from pathlib import Path
import gzip,hashlib,json,subprocess,sys,tempfile
root=Path(__file__).resolve().parent
formula,cover,roster,census,binary,reference,out=map(Path,sys.argv[1:8]);tapes=list(map(Path,sys.argv[8:]))
def raw(p):
 b=p.read_bytes();return gzip.decompress(b) if p.name.endswith('.gz') else b
def parse(line):
 items=list(map(int,line.split()));i=items.index(0);assert items[-1]==0 and all(h>0 for h in items[i+1:-1]);return (items[:i],items[i+1:-1])
R=21602;guards=json.loads(raw(roster));delta=json.loads(census.read_bytes());nterms=delta.get('added',[]);un=delta.get('units',[]);targets=[]
for i in nterms:targets.append((i,None,guards[i]))
for i,ls in un:
 for u in ls:targets.append((i,u,guards[i]+[-u]))
assert targets and len(guards)==2191
fields=json.loads(reference.read_bytes());orig=raw(formula);assert hashlib.sha256(orig).hexdigest()==fields['original_sha256']
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
assert git(raw(cover))==fields['canonical_guard_git']
blob=b''.join(raw(p).rstrip()+b'\n' for p in tapes);entries=list(map(parse,blob.decode().splitlines()))
with tempfile.TemporaryDirectory(dir='/dev/shm')as td:
 d=Path(td);(d/'rows').write_bytes(blob);(d/'targets').write_text(''.join(' '.join(map(str,[j,*g,0]))+'\n'for j,(i,u,g)in enumerate(targets)))
 answer=subprocess.run([str(binary.resolve()),str(formula.resolve()),str(d/'rows'),str(d/'targets'),str(d/'final'),'2'],capture_output=True,text=True,check=True)
 results=[list(map(int,l.split()))for l in answer.stdout.splitlines()];assert len(results)==len(targets) and all(x[1]==1 and x[2]==1 for x in results)
 entries+=list(map(parse,(d/'final').read_text().splitlines()))
chosen=[]
for i,u,g in targets:
 inv=set(-v for v in g)
 idx=next(j for j,(r,_) in enumerate(entries) if all(v in inv for v in r));chosen.append(idx)
needed=set();stack=chosen.copy()
while stack:
 k=stack.pop()
 if k in needed:continue
 needed.add(k);stack.extend(j-R-1 for j in entries[k][1] if j>R)
index=sorted(needed);table={j:R+1+k for k,j in enumerate(index)}
reduced=[(entries[k][0],[j if j<=R else table[j-R-1] for j in entries[k][1]])for k in index]
packet=dict(original_rows=R,original_sha256=fields['original_sha256'],original_git=fields['original_git'],canonical_guard_git=fields['canonical_guard_git'],canonical_worker=fields['canonical_worker'],targets=[dict(canonical_id=i,proved_literal=u,clause_id=table[k])for(i,u,g),k in zip(targets,chosen)],steps=reduced,step_count=len(reduced),hints=sum(len(h)for c,h in reduced),basis='Only authenticated original rows and earlier global positive-RUP additions.')
out.write_text(json.dumps(packet,separators=(',',':'))+'\n')
subprocess.run([sys.executable,str(root/'verify.py'),str(formula),str(cover),str(out)],check=True)
