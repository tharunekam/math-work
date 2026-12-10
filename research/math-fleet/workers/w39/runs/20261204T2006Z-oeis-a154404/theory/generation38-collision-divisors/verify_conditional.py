"""Exact conditional weighted collision-capacity certificate for even target progressions."""
from fractions import Fraction as Q
from collections import defaultdict,Counter
from math import gcd,lcm
from vector_profiles import conditional_profiles
import run_table as c
import json,time
D=12
UNITS=[a for a in range(D) if gcd(a,D)==1]
COORDS=[(m,a) for m in (1,2,4) for a in UNITS]
# Discovered weights are simple rationals; no floating value is used here.
WEIGHTS=[0,0,88,88,0,62,22,40,41,1,41,1]

def group_max(P,coords,weights):
    W=sum(weights);groups=defaultdict(list)
    for (m,a),w in zip(coords,weights):
        if w:groups[gcd(P,m)].append((m,a,w))
    masses={}
    for g,rows in groups.items():
        q=P//g
        if g==P or P%4==0 and g==P//2 or P%8==4 and g==P//4:continue
        h=gcd(q,D);aweights={}
        for x in range(h):
            if gcd(x,h)==1:
                aweights[x]=sum(w for m,a,w in rows if (x-a*(m//g))%h==0)
        masses[g]=Q(c.phi[h]*max(aweights.values()),W*c.phi[q])
    odd=max((min(2,c.phi[P//g])*v for g,v in masses.items() if g%2),default=Q(0));even=Q(0)
    for g,v in masses.items():
        if g%2:continue
        if P%4:b=v
        else:
            h=gcd(P,P//2-g);b=min(2,c.phi[P//g])*v if g==h else v+masses.get(h,0)
        even=max(even,b)
    return odd+even

def exact(P,p,coords,weights):
    L=lcm(P,D);W=sum(weights);d=defaultdict(Q)
    v=[];x,y=0,1
    for i in range(P):v.append(x);x,y=y,(x+y)%p
    assert (x,y)==(0,1)
    for (m,a),w in zip(coords,weights):
        if not w:continue
        units=[u for u in range(a,L,D) if gcd(u,L)==1]
        assert units
        for u in units:d[v[m*u%P]]+=Q(w,W*len(units))
    assert sum(d.values())==1
    return max(Q(0),max((v for r,v in d.items() if r),default=Q(0))-d[0])

def verify(coords,weights,limit=1800):
    W=sum(weights);C=Q(0);short=[];long=[];seen=c.known()|c.load_extra();excl=set(seen.values());excl.update(d for n in c.periods for d in range(182,n+1,2) if n%d==0)
    for (m,a),w in zip(coords,weights):
        fs=c.factorint(c.fib(m)[0]);assert all(p==2 or p in seen for p in fs);C+=Q(w*sum(p!=2 for p in fs),W)
    for p,P in seen.items():
        z=exact(P,p,coords,weights);(short if P<=180 else long).append(z)
    B=sum(Q(2*c.phi[D]*max(w for (j,a),w in zip(coords,weights) if j==m),W*c.icbrt(2*(c.N//m)**2//9)) for m in set(m for m,a in coords))
    scanned=partitioned=parts_count=0
    for P in range(182,c.N+1,2):
        if P in excl:continue
        b=group_max(P,coords,weights)
        if b<=B:continue
        scanned+=1;R,small=c.extracted(P)
        for p in small:
            assert p not in seen;seen[p]=P;z=exact(P,p,coords,weights);assert z<=b;long.append(z)
        if R<=1:continue
        if P<=limit:
            den,parts=conditional_profiles(P,coords,D,R);partitioned+=1;parts_count+=len(parts)
            for r,vs in parts:
                v=Q(max(sum(a*b for a,b in zip(v,weights)) for v in vs),W*den);assert v<=b
                long.extend([v]*c.capacity(P,r,10**6))
        else:long.extend([b]*c.capacity(P,R,10**6))
    short=sorted(short+[Q(0)]*100,reverse=True);long=sorted(long+[B]*1000,reverse=True);rows=[]
    for s in range(100):
        z=C+sum(short[:s]);k=0
        if z>=3:break
        while z+long[k]<3:z+=long[k];k+=1
        rows.append([s,k,str(z)])
    return dict(d=D,coords=coords,weights=weights,charge=str(C),infinite=str(B),scanned=scanned,partitioned=partitioned,parts_count=parts_count,exact_primes=len(seen),table=rows)

if __name__=='__main__':
    start=time.time();out=verify(COORDS,WEIGHTS);print(out,'seconds',time.time()-start,flush=True);json.dump(out,open('conditional-result.json','w'),indent=2)
