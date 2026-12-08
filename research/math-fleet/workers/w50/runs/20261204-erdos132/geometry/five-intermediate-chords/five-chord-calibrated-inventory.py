"""Orbit representatives and admissible seed branches on each five-chord host."""
from itertools import combinations,product
from pathlib import Path
import json,runpy,sys
here=Path(__file__).resolve().parent
geo=runpy.run_path(str(here/'five-chord-models.py'))
search=runpy.run_path(str(here/'calibrated-cramer-support.py'))
lib=search['lib']

def inventory(model):
    topology=geo['models']()[model];h=topology['h'];P=[(a,b%h) for a,b in topology['P']]
    pts,D,old,k,norm=lib['geometry_model'](model)
    group=set()
    for s,t,j in product((-1,1),(-1,1),range(h)):
        shift=min(a for a,b in P)-min(s*a for a,b in P)
        for v in range(h):
            image=[(s*a+shift,(t*b+j*a+v)%h) for a,b in P]
            if set(image)==set(P):group.add(tuple(P.index(p) for p in image))
    def edge(x,y):return old.index(norm(pts[x][0]-pts[y][0],pts[x][1]-pts[y][1]))
    action=[]
    for p in sorted(group):
        colors=[None]*len(old)
        for a,b in combinations(range(5),2):
            c=edge(a,b);z=edge(p[a],p[b]);assert colors[c] in (None,z);colors[c]=z
        assert set(colors)==set(range(len(old)))
        action.append((p,colors))
    bank=lib['templates'](model);keys={tuple(S['tag']):i for i,S in enumerate(bank)}
    classes={}
    for i,S in enumerate(bank):
        typ,a,hue,b,c=S['tag'];images=[]
        for p,C in action:
            if typ=='two':
                tag=(typ,p[a],C[hue],p[b],C[c]) if p[a]<p[b] else (typ,p[b],C[c],p[a],C[hue])
            else:tag=(typ,p[a],C[hue],min(p[b],p[c]),max(p[b],p[c]))
            images.append(keys[tag])
        rep=min(images);classes.setdefault(rep,[]).append(i)
    ans=[]
    for seed,orbit in sorted(classes.items()):
        q=search['project'](model,seed,True)
        ans.append(dict(seed=seed,orbit=orbit,branches=q['branches']))
    return dict(model=model,labelled=len(bank),group=action,classes=ans)
if __name__=='__main__':
    print(json.dumps(inventory(int(sys.argv[1])),separators=(',',':')))
