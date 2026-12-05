"""Further refine only the one unresolved descendant of the initial 190 cells."""
from pathlib import Path
import json
from refine_mix import mixture

P=Path(__file__).parent;d=json.loads((P/'router-certificate.json').read_text())
pts=[tuple(16*x for x in d['vertices_deci_thirds'][i]) for i in d['simplices'][57]]
f=P/'refined/57.json'
tree=json.loads(f.read_text())
def descend(points,t,depth=0):
    if 'policies' in t:return t
    if 'children' not in t:
        v=mixture(points,75,183+depth*163,wide=True)
        if 'policies' in v:return v
        if depth>=9:return v
        q=v['edge']
        if not all((x+y)%2==0 for x,y in zip(points[q[0]],points[q[1]])):
            raise RuntimeError('subdivision requires a finer common denominator')
        t={'edge':q,'children':[{},{}]}
    i,j=t['edge'];mid=tuple((x+y)//2 for x,y in zip(points[i],points[j]))
    assert all(2*z==x+y for x,y,z in zip(points[i],points[j],mid))
    left=points.copy();left[j]=mid;right=points.copy();right[i]=mid
    t['children']=[descend(left,t['children'][0],depth+1),descend(right,t['children'][1],depth+1)]
    return t
finished=descend(pts,tree)
tmp=f.with_suffix('.tmp');tmp.write_text(json.dumps(finished,separators=(',',':')));tmp.replace(f)
