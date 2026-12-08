"""Seven named squared lengths on a circle with four rim sites and its center.

For a general five-point frame, each extra site either has three named
spokes or is the circumcenter of three pins. All Cramer words and all
circumcenters are included. Seven separated nonzero colors make a
specialization faithful on original sites.
"""
from collections import Counter
from itertools import combinations,product
from math import prod
import json

def grade(ts,p):
    def unit(t):return ((1-t*t)*pow(1+t*t,-1,p)%p,2*t*pow(1+t*t,-1,p)%p)
    pts=[(0,0),(1,0),*map(unit,ts)]
    def norm(a):return (a[0]*a[0]+a[1]*a[1])%p
    def dist(a,b):return norm((a[0]-b[0],a[1]-b[1]))
    colors=sorted({dist(a,b) for a,b in combinations(pts,2)})
    if len(colors)!=7 or 0 in colors:return None
    hues=set(colors);bank=set()
    def accept(z):
        if z not in pts and len({dist(z,t) for t in pts}-hues)<=1:bank.add(z)
    for i,j,l in combinations(range(5),3):
        x,y=pts[i];a,b=pts[j];v,w=pts[l]
        A,B,C,F=2*(a-x),2*(b-y),2*(v-x),2*(w-y)
        den=(A*F-B*C)%p
        if not den:return None
        inv=pow(den,-1,p)
        t1=(norm(pts[j])-norm(pts[i]))%p;t2=(norm(pts[l])-norm(pts[i]))%p
        def place(d,e):
            d=(d+t1)%p;e=(e+t2)%p
            return ((d*F-e*B)*inv%p,(A*e-C*d)*inv%p)
        accept(place(0,0))
        for u,v,w in product(colors,repeat=3):
            z=place(u-v,u-w)
            if dist(z,pts[i])==u:accept(z)
    points=pts+sorted(bank)
    E=[[dist(a,b) for b in points[:i]] for i,a in enumerate(points)]
    best=5;hist=Counter()
    def visit(selected,start,h):
        nonlocal best
        best=max(best,len(selected));hist[len(selected)]+=1
        for j in range(start,len(points)):
            new=h|{E[j][a] for a in selected}
            if len(new)<=8:visit(selected+(j,),j+1,new)
    visit(tuple(range(5)),5,hues)
    return dict(prime=p,parameters=ts,pins=pts,hues=colors,candidate_bank=sorted(bank),
                maximum=best,sizes=dict(sorted(hist.items())))
if __name__=='__main__':
    rows=[grade(ts,p) for p,ts in [(1009,(2,3,5)),(2017,(2,5,11)),(2521,(3,7,19)),(3373,(4,9,23))]]
    rows=[r for r in rows if r is not None];assert rows and all(r['maximum']<17 for r in rows)
    print(json.dumps(rows,separators=(',',':')))
