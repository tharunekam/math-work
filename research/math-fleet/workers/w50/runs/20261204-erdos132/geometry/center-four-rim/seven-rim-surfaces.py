"""Hypersurface supports of a sixth site on a seven-color centered rim.

Work in split coordinates (z,w) with squared distance (dz)(dw). After
multiplying by D=z1*z2*z3 the four unit-circle pins are polynomial pairs.
A rim relabeling reduces the choice of named triple or circumcenter triple
to two orbits. The residue grading uses every triple.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
from flint import fmpz_mpoly_ctx
import json,sys
ctx=fmpz_mpoly_ctx.get(('a','b','c'))
vs=ctx.gens();I=ctx.constant(1);O=ctx.constant(0)
def key(f):return tuple((tuple(map(int,m)),int(c)) for m,c in sorted(f.to_dict().items()))
def geometry():
    D=vs[0]*vs[1]*vs[2]
    p=[(O,O),(D,D)]+[(D*t,D//t) for t in vs]
    def dist(a,b):return (a[0]-b[0])*(a[1]-b[1])
    old=[]
    for a,b in combinations(p,2):
        x=dist(a,b)
        if x not in old:old.append(x)
    assert len(old)==7
    return p,old,D,dist
def project(frame):
    p,h,D,dist=geometry()
    oldnorm=[x*y for x,y in p]
    def system(i,j,l):
        A,B=p[j][1]-p[i][1],p[j][0]-p[i][0]
        C,F=p[l][1]-p[i][1],p[l][0]-p[i][0]
        return A,B,C,F,A*F-B*C
    guards=[D,*h,*(x-y for x,y in combinations(h,2)),*[system(*t)[-1] for t in combinations(range(5),3)]]
    @lru_cache(maxsize=None)
    def splits(z):
        p=ctx.from_dict(dict(z))
        return tuple(key(f) for f,e in p.factor()[1])
    def factors(z):
        if not z:raise ArithmeticError('unexpected zero angular event')
        z=z//z.term_content()
        return splits(key(z))
    bans={f for g in guards for f in factors(g)}
    i,j,l=frame
    A,B,C,F,den=system(i,j,l)
    table=defaultdict(set);stats=defaultdict(int)
    for vals in [None,*product(range(7),repeat=3)]:
        if vals is None:
            a=b=c=O;word=-1
        else:
            a,b,c=[h[v] for v in vals];word=(vals[0]*7+vals[1])*7+vals[2]
        u,v=a-b+oldnorm[j]-oldnorm[i],a-c+oldnorm[l]-oldnorm[i]
        X=u*F-B*v;Y=A*v-u*C;d=den
        g=d.gcd(X).gcd(Y);X=X//g;Y=Y//g;d=d//g
        if any(X==d*x and Y==d*y for x,y in p):
            stats['known']+=1;continue
        q=(X-d*p[i][0])*(Y-d*p[i][1])-a*d*d
        hd=[v*d for v in h]
        if vals is not None:
            Dists=[(a+oldnorm[t]-oldnorm[i])*d+X*(p[i][1]-p[t][1])+Y*(p[i][0]-p[t][0]) for t in range(5) if t not in frame]
            assert len(Dists)==2
            x,y=Dists
            tests=[x-y]+[w-z for w in (x,y) for z in hd]
            if q:
                q=q//q.term_content()
                excluded=q
                if all(tests):
                    for t in tests:
                        excluded=excluded//excluded.gcd(t)
                        if excluded.is_constant():break
                    q=q//excluded
                events=[q]
            else:
                if not all(tests):raise ArithmeticError(('generic sixth site',frame,word))
                events=tests
        else:
            allh=[(X-d*x)*(Y-d*y) for x,y in p]
            base=[v*d*d for v in h]
            fresh=[]
            for z in allh:
                if z not in base+fresh:fresh.append(z)
            if len(fresh)<2:raise ArithmeticError('generic sixth circumcenter')
            x,y=fresh[:2]
            events=[x-y]+[w-z for w in (x,y) for z in base]
        fs={f for t in events for f in factors(t)}-bans
        for f in fs:table[f].add(word)
        stats['possible' if fs else 'excluded']+=1
    return dict(frame=frame,guards=len(bans),counts=stats,
                surfaces=[dict(poly=f,words=sorted(ids)) for f,ids in sorted(table.items())])
if __name__=='__main__':
    v=project(tuple(map(int,sys.argv[1:])));print(json.dumps(v,separators=(',',':')))
