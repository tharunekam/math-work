"""Exact clipping and face-poset triangulation of the residual ten-vertex weight polytope."""
from functools import cache, reduce
from math import gcd
from pathlib import Path
import json

P = Path(__file__).parent
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def bits(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask-=b
def exact_poly(rows,n):
    points=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    used=list(rows[:n])
    for row in rows[n:]:
        vals=[dot(row,p) for p in points]
        active=[sum((dot(r,p)==0)<<i for i,r in enumerate(used)) for p in points]
        points_kept=set(p for p,v in zip(points,vals) if v>=0)
        for i,hi in enumerate(vals):
            if hi<=0:continue
            for j,hj in enumerate(vals):
                if hj>=0:continue
                cap=active[i]&active[j]
                if any(k not in (i,j) and cap&a==cap for k,a in enumerate(active)):continue
                q=[hi*y-hj*x for x,y in zip(points[i],points[j])]
                d=reduce(gcd,q)
                points_kept.add(tuple(x//d for x in q))
        points=sorted(points_kept)
        used.append(row)
    return points
def triang(rows,points):
    facets=[sum((dot(c,v)==0)<<i for i,v in enumerate(points)) for c in rows]
    @cache
    def faces(mask):
        sub=set(mask&s for s in facets)-{0,mask}
        return sorted(m for m in sub if not any(m!=s and m&s==m for s in sub))
    @cache
    def rec(mask,dim):
        if mask.bit_count()==dim+1:return [tuple(bits(mask))]
        fs=faces(mask)
        a=max(bits(mask),key=lambda k:(sum(f>>k&1 for f in fs),-k))
        return [tuple(sorted((a,*v))) for f in fs if not f>>a&1 for v in rec(f,dim-1)]
    return sorted(set(rec((1<<len(points))-1,len(points[0])-1)))
def run():
    data=json.loads((P/'polytope.json').read_text())
    rows=data['constraints']
    n=len(rows[0])
    scale=data['scale']
    hom=exact_poly(rows,n)
    assert all(scale%sum(p)==0 for p in hom)
    pts=sorted(tuple(v*(scale//sum(p)) for v in p) for p in hom)
    assert pts==list(map(tuple,data['vertices']))
    cells=triang(rows,pts)
    assert all(len(set(v))==n for v in cells)
    (P/'triangulation.json').write_text(json.dumps({'scale':scale,'vertexCount':len(pts),'simplices':cells},separators=(',',':'))+'\n')
    print(len(pts),len(cells),flush=True)
if __name__=='__main__':run()
