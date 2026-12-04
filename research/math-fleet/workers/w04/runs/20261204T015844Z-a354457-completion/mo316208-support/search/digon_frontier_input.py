"""Export the literal edges of all permitted neutral rows for degree-core search."""
import gzip,json
from pathlib import Path
from paired_cap import geometry
base=Path(__file__).parent;d=base/'C181-degree-frontier';d.mkdir(exist_ok=True);C,p,b,O,I,g=geometry(True,False);rows=[]
stored=base/'C181-float-pack/rows.json'
read_rows=stored.read_bytes()if stored.exists()else gzip.decompress(stored.with_suffix('.json.gz').read_bytes())
for key,es in json.loads(read_rows):
    kind=0 if key is None else 1 if key[1:]==[1,True] else 2 if key[2] else 3
    rows.append((kind,es))
for row in json.loads((base/'C181-coupled-menu.json').read_text()):rows.append((4,row['edges']))
for row in json.loads((base.parent/'review/C181-refined-single-arms.json').read_text()):rows.append((2 if row['forward'] else 3,row['edges']))
with (d/'rows.txt').open('w') as f:
    ou=sorted(x for x in O if x>=0);ins=sorted(y for y in I if y>=0 and y!=143)
    print(len(ou),*ou,len(ins),*ins,len(rows),file=f)
    for kind,es in rows:print(kind,len(es),*(x for e in es for x in e),file=f)
print(len(rows))
