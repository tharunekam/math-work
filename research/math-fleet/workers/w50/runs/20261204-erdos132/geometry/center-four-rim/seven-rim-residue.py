"""Good-prime witnesses for seven-color centered-rim hypersurfaces.

The plane uses split coordinates with square metric X*Y. Every candidate
with a missing color comes from three named spokes or a circumcenter. On
an antipodal frame a collinear three-named triple is combined with the
equal pair of omitted spokes at the two remaining pins.
"""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from random import Random
import json,sys
from flint import nmod_poly

def board(z,p,antipodal=False):
    if 0 in z or 1 in z or len(set(z))!=3:return None
    pts=[(0,0),(1,1)]+[(v,pow(v,-1,p)) for v in z]
    def dist(a,b):return (a[0]-b[0])*(a[1]-b[1])%p
    def N(a):return a[0]*a[1]%p
    colors=sorted({dist(a,b) for a,b in combinations(pts,2)})
    if len(colors)!=7 or 0 in colors:return None
    hue=set(colors);bank=set()
    def accept(q):
        if q not in pts and len({dist(q,a) for a in pts}-hue)<=1:bank.add(q)
    def solver(i,j,l,m):
        A=pts[j][1]-pts[i][1];B=pts[j][0]-pts[i][0]
        C=pts[m][1]-pts[l][1];F=pts[m][0]-pts[l][0]
        H=(A*F-B*C)%p
        if not H:return None
        iv=pow(H,-1,p);x=N(pts[j])-N(pts[i]);y=N(pts[m])-N(pts[l])
        return lambda u,v:(((u+x)*F-(v+y)*B)*iv%p,((v+y)*A-(u+x)*C)*iv%p)
    singular=0
    for i,j,l in combinations(range(5),3):
        solve=solver(i,j,i,l)
        if solve is None:
            singular+=1
            if not antipodal:return None
            a,b=[t for t in range(5) if t not in (i,j,l)]
            solve=solver(i,j,a,b)
            if solve is None:return None
            for h1,h2 in product(colors,repeat=2):
                q=solve(h1-h2,0)
                if dist(q,pts[i])==h1 and dist(q,pts[l]) in hue:accept(q)
            continue
        accept(solve(0,0))
        for h1,h2,h3 in product(colors,repeat=3):
            q=solve(h1-h2,h1-h3)
            if dist(q,pts[i])==h1:accept(q)
    if antipodal and singular!=1:return None
    P=pts+sorted(bank)
    edges=[[dist(q,a) for a in P[:i]] for i,q in enumerate(P)]
    mx=5;large=Counter()
    def visit(s,a,h):
        nonlocal mx
        mx=max(mx,len(s))
        if len(s)>=17:
            freqs=Counter(edges[i][j] for j,i in combinations(s,2))
            large[len(s),sum(n<=len(s) for n in freqs.values())]+=1
        for j in range(a,len(P)):
            if len(s)+len(P)-j<=mx and len(s)+len(P)-j<17:break
            nxt=h|{edges[j][i] for i in s}
            if len(nxt)<=8:visit(s+(j,),j+1,nxt)
    visit(tuple(range(5)),5,hue)
    return dict(bank=len(bank),max=mx,large=[[n,k,v] for (n,k),v in sorted(large.items())])
def grade(poly):
    deg=[max(m[i] for m,c in poly) for i in range(3)]
    k=min((i for i in range(3) if deg[i]),key=lambda i:deg[i])
    rng=Random(132)
    for p in (1009,2017,2521,3373,7561,10009,15121,20161,65521,65537,131071):
        for _ in range(64):
            z=[rng.randrange(2,p-1) for j in range(3)]
            cs=[0]*(deg[k]+1)
            for m,c in poly:
                for j in range(3):
                    if j!=k:c=c*pow(z[j],m[j],p)%p
                cs[m[k]]=(cs[m[k]]+c)%p
            if not cs[-1]:continue
            for r,_ in nmod_poly(cs,p).roots():
                z[k]=int(r);q=board(z,p)
                if q and all(t>=2 for n,t,c in q['large']):
                    return dict(prime=p,point=z[:],**q)
    return dict(pending=True)
if __name__=='__main__':
    if sys.argv[1]=='antipodal':
        out=[]
        for p,a,b in ((1009,5,11),(2017,7,19),(2521,3,23)):
            q=board([p-1,a,b],p,True)
            if q:out.append(dict(prime=p,point=[p-1,a,b],**q))
        assert out and all(x['max']<17 for x in out)
    else:
        d=json.loads(Path(sys.argv[1]).read_bytes())
        out=[dict(id=i,**grade(r['poly'])) for i,r in enumerate(d['surfaces'])]
    print(json.dumps(out,separators=(',',':')))
