"""Exact ten-vertex isomorphism classes after both previously certified support folds."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from nine_types import canonical
from model import NEIGHBORS
P=Path(__file__).resolve().parent

def classes():
    wagner=json.loads((P.parent/'support-homomorphisms.json').read_text())['maximal_homomorphic_masks']
    nine=json.loads((P.parent/'nine'/'support-extension.json').read_text())['maximalHomomorphisms']
    masks=[r['mask'] for r in wagner+nine]
    positive=[(1<<i)|(1<<j) for i,j in [(8,9),(11,12),(9,14),(12,15)]]
    remaining=defaultdict(list)
    for v in combinations(range(16),10):
        m=sum(1<<i for i in v)
        if not m&255 or not all(m&p for p in positive) or any(m&c==m for c in masks):continue
        k,o=canonical(m);remaining[k].append((m,o))
    out=[]
    for k,r in sorted(remaining.items()):
        edges=[(i,j) for l,(i,j) in enumerate(combinations(range(10),2)) if k>>l&1]
        out.append(dict(key=k,edges=edges,representative=list(r[0]),instances=len(r)))
    return out

def poly(edges):
    from scipy.optimize import linprog
    from scipy.spatial import HalfspaceIntersection
    import numpy as np
    n=10;masks=[m for m in range(1<<n) if all(m>>i&1==0 or m>>j&1==0 for i,j in edges)]
    maximal=[m for m in masks if all((m|1<<i) not in masks for i in range(n) if not m>>i&1)]
    rows=[[int(i==j) for i in range(n)] for j in range(n)]+[[2-5*(m>>i&1) for i in range(n)] for m in maximal]
    q=np.array(rows);A=q[:,:-1]-q[:,-1,None];b=q[:,-1]
    center=linprog(np.r_[np.zeros(n-1),-1.],A_ub=np.c_[-A,np.linalg.norm(A,axis=1)],b_ub=b,bounds=[(None,None)]*(n-1)+[(0,None)])
    points=HalfspaceIntersection(np.c_[-A,-b],center.x[:-1]).intersections
    vv=set()
    for x in points:
        p=[Fraction(float(y)).limit_denominator(10000) for y in x];p.append(1-sum(p));p=tuple(p)
        assert all(sum(a*b for a,b in zip(g,p))>=0 for g in rows)
        vv.add(p)
    vertices=sorted(vv)
    return rows,vertices
if __name__=='__main__':
    graphs=classes();print([(r['key'],len(r['edges']),r['instances']) for r in graphs],flush=True)
    target=max(graphs,key=lambda r:len(r['edges']))
    rows,vv=poly(target['edges']);print('ten graph',target['edges'],'rows',len(rows),'candidate vertices',len(vv),flush=True)
    from math import lcm
    scale=lcm(*(x.denominator for p in vv for x in p))
    data={'graphs':graphs,'target':target['key'],'constraints':rows,'scale':scale,'vertices':[[int(scale*x) for x in p] for p in vv]}
    (P/'polytope.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
