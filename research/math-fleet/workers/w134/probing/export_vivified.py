"""Map a strengthened proof to the original DIMACS IDs and discard unused derivations."""
from pathlib import Path
import sys,gzip
from hashlib import sha256
from choose_proof import read_proof
c,p,dirpath=map(Path,sys.argv[1:4])
vs,db,r,base=read_proof(c,p)
rows=[[vs[v//2] if v%2 else -vs[v//2] for v in row] for row in db[:base]]
hints=[[] for _ in rows]
for line in (dirpath/'vivified-plan').open():
    vals=list(map(int,line.split()));i=vals[0];mid=vals.index(0,1)
    assert len(rows)==i
    rows.append(vals[1:mid]);hints.append(vals[mid+1:])
assert rows[-1]==[]
seen=set();todo=[len(rows)-1]
while todo:
    j=todo.pop()
    if j not in seen:
        seen.add(j);todo.extend(hints[j])
original=[tuple(list(map(int,line.split()))[:-1]) for line in c.read_text().splitlines() if line and line[0] not in 'pc']
lookup={a:i+1 for i,a in enumerate(original)}
ids={j:lookup[tuple(rows[j])] for j in seen if j<base}
n=len(original)
with (dirpath/'vivified.lrat').open('w') as f:
    for j in sorted(seen):
        if j>=base:
            n+=1;ids[j]=n;print(n,*rows[j],0,*(ids[k] for k in hints[j]),0,file=f)
raw=(dirpath/'vivified.lrat').read_bytes()
(dirpath/'vivified.lrat.gz').write_bytes(gzip.compress(raw,mtime=0))
print('inputs',sum(j<base for j in seen),'learned',sum(j>=base for j in seen),'learned literal mass',sum(len(rows[j]) for j in seen if j>=base),'hints',sum(len(hints[j]) for j in seen),'sha256',sha256(raw).hexdigest())
