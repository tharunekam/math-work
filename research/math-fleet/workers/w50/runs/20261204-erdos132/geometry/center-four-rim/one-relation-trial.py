"""Finite-field trial of the calibrated bank on one-constraint angular frames.
Uses split coordinates X,Y and squared distances (X-X')(Y-Y').
"""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import json,runpy,sys
# The shared quadratic finite-field implementation represents a+b*sqrt(delta).
def shared():
    home=Path(__file__).resolve().parent
    for p in [home.parent/'five-intermediate-chords',Path(sys.argv[-1])]:
        q=p/'weak-old-fibers.py'
        if q.is_file():return runpy.run_path(str(q))['Residue']
    raise FileNotFoundError('pass the five-intermediate-chords source directory')
R=shared()
def grade(model,p,x,y):
    K=R(p)
    if model=='radius':
        w=next(z for z in range(2,p) if (z*z-z+1)%p==0)
        z=[1,w,x,y]
    elif model=='isosceles':z=[1,x,pow(x,-1,p),y]
    elif model=='trapezoid':z=[1,x,y,x*y%p]
    else:raise ValueError(model)
    pins=[(0,0)]+[(t,pow(t,-1,p)) for t in z]
    def dist(a,b):return K.mul(K.sub(a[0],b[0]),K.sub(a[1],b[1]))
    def N(a):return dist(a,(0,0))
    old=sorted({dist(a,b) for a,b in combinations(pins,2)})
    assert len(old)==(5 if model=='trapezoid' else 6) and 0 not in old
    H=set(old);bank=set();wild=set()
    def accept(q):
        if q not in pins and len(H|{dist(q,a) for a in pins})<=8:bank.add(q)
    def line(i,j,t=0):
        a,b=pins[i],pins[j]
        return (b[1]-a[1])%p,(b[0]-a[0])%p,(N(b)-N(a)+t)%p
    def intersect(l,r):
        a,b,c=l;d,e,f=r
        det=(a*e-b*d)%p
        if not det:return None
        inv=pow(det,-1,p);return ((c*e-b*f)*inv%p,(a*f-c*d)*inv%p)
    def oldcircle(i,h,l):
        a,b,c=l
        assert a and b
        X,Y=pins[i]
        # (s-X)*(c-a*s-b*Y)=b*h.
        c0=(X*(b*Y-c)-b*h)%p;c1=(c-b*Y+a*X)%p;c2=-a%p
        for t in K.roots(c2,c1,c0):
            yy=K.scale(K.sub(c,K.scale(t,a)),pow(b,-1,p));accept((t,yy))
    ps=list(combinations(range(5),2))
    for i,j in ps:
        for h,g in product(old,repeat=2):oldcircle(i,h,line(i,j,h-g))
        for a in range(5):
            if a!=i and a!=j:
                for h in old:oldcircle(a,h,line(i,j))
    for i,j,k in combinations(range(5),3):
        q=intersect(line(i,j),line(i,k));assert q is not None;accept(q)
    for (i,j),(k,l) in combinations(ps,2):
        if len({i,j,k,l})!=4:continue
        a,b,c=line(i,j);d,e,f=line(k,l)
        q=intersect((a,b,c),(d,e,f))
        if q is not None:accept(q)
        elif (a*f-c*d)%p==0 and (b*f-c*e)%p==0:
            iv=pow(b,-1,p);wild.add((a*iv%p,1,c*iv%p))
    pts=pins+sorted(bank)
    spokes=[{dist(t,a) for a in pins}-H for t in pts[5:]]
    colors=list(sorted({frozenset(v) for v in spokes},key=lambda v:(len(v),sorted(v))))
    # Exact palette-index recursion: if visits a candidate, add every edge
    # present in that prefix; no graph-level pair assumptions are needed.
    edge=[[dist(a,b) for b in pts[5:i]] for i,a in enumerate(pts[5:],start=5)]
    best=0;visited=0
    def dfs(chosen,candidates,h):
        nonlocal best,visited
        best=max(best,len(chosen));visited+=1
        for pi,j in enumerate(candidates):
            if len(chosen)+len(candidates)-pi<=best:break
            new=h|spokes[j]|({edge[j][k] for k in chosen}-H)
            if len(new)>8-len(H):continue
            cand=[l for l in candidates[pi+1:] if len(new|spokes[l]|({edge[l][j]}-H))<=8-len(H)]
            dfs(chosen+(j,),cand,new)
    dfs((),list(range(len(bank))),set())
    allowance=sum(3-sum((a*px+b*py-c)%p==0 for px,py in pins) for a,b,c in wild) if len(old)==5 else 0
    return dict(model=model,p=p,phases=[x,y],marked=len(old),bank=len(bank),palettes=len(colors),nodes=visited,
                calibrated_max=5+best,free_lines=list(wild),free_allowance=allowance,bound=5+best+allowance)
if __name__=='__main__':
    print(json.dumps([grade(m,1009,7,19) for m in ('radius','isosceles','trapezoid')],separators=(',',':')))
