"""Breadth-first rational split 2/3-isogeny component enumeration and point propagation."""
from collections import Counter,deque
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import gzip,json
from split_isogenies import Curves,images,src
from general_inputs import emit

def main():
    sources=[(sid,tuple(map(Q,rr)),[tuple(map(Q,p)) for p in pp]) for kind in ['orig','ray','external'] for sid,rr,pp in src(kind)]
    models=Curves();queue=deque();labels={}
    for sid,e,ps in sources:
        row,_,_=models.identify(e);row['sources'].append(sid);labels[sid]=row['id'];queue.append((sid,0,e,ps,()));row['depth']=0
    roots_initial=len(models.rows);seen_depth={r['id']:0 for r in models.rows}
    edges=[];chosen={}
    while queue:
        sid,depth,e,ps,path=queue.popleft()
        for deg,t,E,qs in images(e,ps):
            assert all(y*y==prod(x-r for r in E) for x,y in qs)
            row,a,u=models.identify(E);idx=row['id']
            edges.append((sid,path,deg,str(t),idx))
            if idx in seen_depth:continue
            seen_depth[idx]=depth+1;row['depth']=depth+1;row['path']=path+((deg,str(t)),);row['source']=sid
            roots=tuple(map(Q,row['roots']))
            new={u*u*(x-a):abs(u**3*y) for x,y in qs if y}
            points=list(sorted(new.items()))
            assert all(y*y==prod(x-r for r in roots) for x,y in points)
            row['points']=[list(map(str,p)) for p in points];chosen[idx]=row
            queue.append((sid,depth+1,roots,points,row['path']))
    with open('isogeny-later-input.txt','w') as f:
        for r in chosen.values():
            if r['depth']>=2:emit(r['roots'],r['points'],[],f)
    with gzip.GzipFile('isogeny-components.jsonl.gz','wb',mtime=0) as f:
        for r in chosen.values():f.write((json.dumps(r,separators=(',',':'))+'\n').encode())
    with gzip.GzipFile('isogeny-edges.jsonl.gz','wb',mtime=0) as f:
        for e in edges:f.write((json.dumps(e,separators=(',',':'))+'\n').encode())
    print('input lists',len(sources),'input Q-classes',roots_initial,'additional Q-classes',dict(Counter(r['depth'] for r in chosen.values())),'edges',len(edges),'max path',max(seen_depth.values()))
if __name__=='__main__':main()
