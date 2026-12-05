"""Check completeness of the published cumulative refinement inputs."""
from pathlib import Path
from hashlib import sha256
import gzip,json
root=Path("turn2/a093811-head")
initial=Path("turn2/a093811-h4-prefix/nine-residual")
survivors=set();n=0
for y in range(10,100):
 binfile=initial/f"{y}.txt.gz"; manifest=json.loads((initial/f"{y}.json").read_text())
 raw=gzip.decompress(binfile.read_bytes()); rows=list(map(int,raw.split())); n+=len(rows)
 assert sha256(binfile.read_bytes()).hexdigest()==manifest["compressed_sha256"] and sha256(raw).hexdigest()==manifest["raw_sha256"] and len(rows)==manifest["count"]
 assert all(a<b for a,b in zip(rows,rows[1:]));assert all(v//10**7==y for v in rows)
 stat=list(map(int,(root/"sparse"/f"{y}.stats").read_text().split()))
 listed=set()
 for line in (root/"sparse"/f"{y}.txt").read_text().splitlines():
  z,lo,hi=line.split(); z=int(z);mask=int(lo,16)+(int(hi,16)<<64)
  assert 0<mask<2**100 and z in rows
  for r in range(100):
   if mask>>r&1: listed.add((z,r))
 assert stat==[y,len(rows),100*len(rows)-len(listed),len(listed),len(set(z for z,r in listed))]
 survivors.update(listed)
def read(p):return [tuple(map(int,l.split())) for l in p.read_text().splitlines()]
stats=[(9,2,n,len(survivors))]
last=(9,2)
for p,s,key in [(9,3,"nine3"),(10,3,"ten3"),(11,3,"ref-11-3"),(12,3,"ref-12-3"),(13,3,"ref-13-3")]:
 children={(z*10**(p-last[0])+d,r+10**last[1]*e) for z,r in survivors for d in range(10**(p-last[0])) for e in range(10**(s-last[1]))}
 inp=read(root/(key+".in")); assert len(inp)==len(children) and set(inp)==children
 out=read(root/(key+".out"));assert len(out)==len(set(out)) and set(out)<=children
 stats.append((p,s,len(inp),len(out)));survivors=set(out);last=p,s
assert not survivors
print(json.dumps(stats))
