"""Independent coordinate evaluation of every distance and area profile at four parameters."""
from itertools import combinations,product
import json
import hexagon_masks as H
from triangle_hexagon import U,add,sub,mul,scale,norm,det

H.U=U+((0,0),)
sites=list(product(range(7),repeat=2))
for d,x,y in [(1,0,0),(1,1,0),(6,3,4),(7,-2,5)]:
    P={p:add(scale(H.U[p[0]],d),mul((x,y),H.U[p[1]])) for p in sites}
    W=(d*d,d*x,d*y,norm((x,y)))
    for p,q in combinations(sites,2):
        assert norm(sub(P[p],P[q]))==H.dot(W,H.squared(p,q))
    noncol=0
    for p,q,r in combinations(sites,3):
        area=det(sub(P[p],P[r]),sub(P[q],P[r]))
        assert area==H.dot(W,H.triple(p,q,r))
        noncol+=area!=0
    print(json.dumps({'parameter':[d,x,y],'physical_sites':len(set(P.values())),
        'distances_checked':1176,'determinants_checked':18424,'nonzero_determinants':noncol}))
