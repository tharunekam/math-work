"""Prepare the exact 484-row subset and cross-check its published saturation indices."""
import argparse,gzip,hashlib,itertools,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('roster',type=Path);p.add_argument('index',type=Path);p.add_argument('output',type=Path);p.add_argument('--first',type=int,default=0);p.add_argument('--stop',type=int,default=5486);a=p.parse_args()
raw=gzip.decompress(a.roster.read_bytes());assert hashlib.sha256(raw).hexdigest()=='7b32490132d05356fe58feba0b3b10ca0baffa34466b122c025b96d955b0c09e' and len(raw)==21357*102
indices=json.loads(a.index.read_bytes());assert len(set(indices))==len(indices)==5486 and indices==sorted(indices)
rows=list(itertools.combinations(range(18),3));assert 0<=a.first<=a.stop<=5486
with a.output.open('w') as target:
 for r in indices[a.first:a.stop]:
  h=int.from_bytes(raw[102*r:102*r+102],'little');assert h.bit_count()==484
  third=[[0]*18 for _ in range(18)]
  for i,(x,y,z) in enumerate(rows):
   if h>>i&1:
    for u,v,w in [(x,y,z),(y,x,z),(x,z,y),(z,x,y),(y,z,x),(z,y,x)]:third[u][v]|=1<<w
  assert all(third[x][y]&third[x][z]&third[y][z] for i,(x,y,z) in enumerate(rows) if not(h>>i&1))
  target.write(str(r)+' '+format(h,'0816b')[::-1]+'\n')
