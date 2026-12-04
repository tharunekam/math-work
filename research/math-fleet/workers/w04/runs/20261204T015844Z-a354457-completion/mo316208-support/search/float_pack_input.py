"""Write the exact-cover matrix for the C181 paired-gadget small-tile subfamily."""
from pathlib import Path
import json
from paired_cap import geometry
from translated_sat import cycle_sets
base=Path(__file__).parent;C,prefix,bulk,O,I,gadgets=geometry(True,False);data=base/'C181-float-pack';data.mkdir(exist_ok=True)
highO=sorted(v for v in O if v>=0);highI=sorted(v for v in I if v>=0 and v!=143);lowO=sorted(v for v in O if v<0);lowI=sorted(v for v in I if v<0)
primary=[(v,0)for v in highO]+[(v,1)for v in highI]+['F1'];allcols=primary+[(v,0)for v in lowO]+[(v,1)for v in lowI];col={s:i for i,s in enumerate(allcols)}
rows=[];notes=[]
def addrow(edges,kind,which):
    if any((a,0)not in col or (b,1)not in col for a,b in edges):return
    if cycle_sets(bulk+prefix+edges):return
    cs=[col[a,0]for a,b in edges]+[col[b,1]for a,b in edges]
    if kind==1:cs.append(col['F1'])
    es=[(O[a],I[b])for a,b in edges];rows.append((kind,cs,es));notes.append([which,edges])
for name in ['wide104.tiles.json','C181-paired-quints.json']:
    for t in json.loads((base/name).read_text()):addrow(list(map(tuple,t)),0,None)
for key,edges in gadgets.items():
    u,k,f=key;addrow(edges,1 if f and k==1 else 2 if f else 3,list(key))
with (data/'matrix.txt').open('w') as handle:
    print(len(allcols),len(primary),max(*O.values(),*I.values())+1,len(rows),file=handle)
    for idx,(kind,cs,es) in enumerate(rows):print(idx,kind,len(cs),*cs,len(es),*(v for e in es for v in e),file=handle)
(data/'rows.json').write_text(json.dumps(notes,separators=(',',':'))+'\n');print('primary',len(primary),'secondary',len(allcols)-len(primary),'rows',len(rows))
