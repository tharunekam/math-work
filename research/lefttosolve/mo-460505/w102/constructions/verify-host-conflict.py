"""Reconstruct the explicit host collision in the five-host guarded Bose assembly."""
import json,sys
from itertools import combinations, product
from pathlib import Path
r=Path(__file__).parent
D=dict(tuple(map(int,ln.split()))for ln in Path(sys.argv[1]).read_text().splitlines())
V=list(product(range(3),repeat=7));vi={x:i for i,x in enumerate(V)}
def add(x,y):return vi[tuple((i+j)%3 for i,j in zip(V[x],V[y]))]
def sub(x,y):return vi[tuple((i-j)%3 for i,j in zip(V[x],V[y]))]
def mul(k,x):return vi[tuple(i*k%3 for i in V[x])]
def span(points):
    S={0}
    for p in points:S={add(q,mul(k,p))for q in S for k in range(3)}
    return S
root=(0,17,947);d=743;other=1633
pts=list(root);seen=set(pts);steps=[]
for i,x in enumerate(pts):
    for y in pts[:i]:
        z=D.get(sub(x,y))
        if z is None:continue
        z=sub(z,add(x,y))
        if z not in seen:seen.add(z);pts.append(z);steps.append([x,y,z])
G=span([d,next(k for k,x in D.items()if x==d)]);G2=span([other,next(k for k,x in D.items()if x==other)])
for a,b,c in combinations(pts,3):
    if sub(a,b)in G and sub(a,c)in G and add(add(a,b),c)!=d:break
else:raise AssertionError('no noncollinear triple on support coset')
extra=next(x for x in pts if x not in G);H=span(G|{extra});assert len(H)==27 and len(H&G2)==3
full=span(G|seen)
print(json.dumps({'partial_source':'filtered-bose-hosts-5.json','triangle':root,'mandatory_joins':steps,'hull_size':len(seen),'first_defect':d,'support_G':sorted(G),'noncollinear_common_triangle':[a,b,c],'additional_point_forcing_host':extra,'forced_vector_host':sorted(H),'full_hull_affine_span_order':len(full),'second_defect':other,'second_support':sorted(G2),'intersection':sorted(H&G2),'consequence':'The second support has a nonshort direction in the forced H but is not contained in H.'},indent=2))
