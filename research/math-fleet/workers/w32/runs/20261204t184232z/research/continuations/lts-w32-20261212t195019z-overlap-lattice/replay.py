"""Independent reduced-rational replay of overlapping translate tiles.
No floating-point distance labels; exact integer energy stress checks.
"""
import itertools
import json
import math
from collections import Counter, defaultdict

CASES = [(8,2,5,[13,17,29,37]),(16,2,5,[13,17,29,37]),
         (24,2,5,[13,17,29,37]),(32,2,5,[13,17,29,37]),
         (24,2,5,[13,17,101,109]),(12,3,5,[13,17,29,37,41,53,61,73,89]),
         (24,3,5,[13,17,29,37,41,53,61,73,89]),(24,2,13,[5,17,29,37])]


def gaussian(p):
    for x in range(1, math.isqrt(p)+1):
        y = math.isqrt(p-x*x)
        if x*x+y*y == p:
            return x,y
    raise ValueError(p)


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def conj(a):
    return a[0],-a[1]


def norm(a):
    return a[0]*a[0]+a[1]*a[1]


def reduce_label(num,den):
    d=math.gcd(num,den)
    return num//d,den//d


def ceiling_log_sqrt(n):
    j=0
    while 4**j<n:
        j+=1
    return j


def tile_case(M,k,p0,ps,mode):
    A=list(itertools.product(range(M),repeat=2))
    n=len(A);g=k*k;Q=p0*math.prod(ps);J=ceiling_log_sqrt(n);D2=2*(M-1)**2
    a0=gaussian(p0);a=[gaussian(p) for p in ps];q=[p0*p for p in ps]
    t=[mul(mul(a0,z),mul(a0,z)) for z in a]
    C=[[] for _ in ps]
    for x,y in A:
        j=(x//(M//k))*k+y//(M//k) if mode=='tile' else (x%k)*k+y%k
        C[j].append((x,y))
    B=[]
    for j in range(g):
        for x,y in C[j]:
            X,Y=q[j]*x+t[j][0],q[j]*y+t[j][1]
            assert math.gcd(math.gcd(X,Y),q[j])==1
            B.append((X,Y,q[j],j))
    assert len(B)==n and len({b[:3] for b in B})==n
    assert all(z[2]>1 for z in B)
    palettes=[set() for _ in ps];pinmaps=[{} for _ in A]
    allgcd=0;R2=Q*max(map(norm,A));edgecount=0;energy_rows=[]
    for bi,(X,Y,d,j) in enumerate(B):
        rr,rem=divmod(Q*(X*X+Y*Y),d*d)
        assert rem==0
        R2=max(R2,rr)
        counts=Counter()
        for i,(x,y) in enumerate(A):
            L=reduce_label((d*x-X)**2+(d*y-Y)**2,d*d)
            assert L[0]>0 and Q%L[1]==0
            allgcd=math.gcd(allgcd,L[0]*(Q//L[1]))
            palettes[j].add(L)
            pinmaps[i][L]=pinmaps[i].get(L,0)|(1<<j)
            counts[L]+=1
            edgecount+=1
        E=sum(v*v for v in counts.values())
        assert d*(E-n)<=(9+72*J)*D2
        if bi==sum(map(len,C[:j])):
            good=sum(v for L,v in counts.items() if L[1]==d)
            distinct_good=sum(L[1]==d for L in counts)
            phi=(p0-1)*(ps[j]-1)
            if d<=M:
                assert good>=(M//d)**2*d*phi
            assert good*good<=distinct_good*E
            energy_rows.append({'q':d,'E':E,'K':len(counts),'goodPins':good,'goodLabels':distinct_good})
    memberships=Counter(L for P in palettes for L in P)
    shared=[L for L,c in memberships.items() if c>1]
    pinshared=[[L for L,m in P.items() if m&(m-1)] for P in pinmaps]
    pair=[];transport=0
    U=[{(x-u,y-v) for x,y in A for u,v in c} for c in C]
    for j,l in itertools.combinations(range(g),2):
        inter=palettes[j]&palettes[l];cert=set()
        vfactor=conj(mul(a[j],a[l]));ufactor=mul(a[j],conj(a[l]));wfactor=mul(a[l],conj(a[j]))
        for h in itertools.product(range(-M,M+1),repeat=2):
            if mul(ufactor,h) not in U[j] or mul(wfactor,h) not in U[l]:
                continue
            vx,vy=mul(vfactor,h);tx,ty=mul(a0,a0)
            L=reduce_label((p0*vx-tx)**2+(p0*vy-ty)**2,p0*p0)
            assert L in inter
            cert.add(L);transport+=1
        pair.append({'j':j,'l':l,'shared':len(inter),'common':sum(L[1]==p0 for L in inter),'certified':len(cert)})
    row={'mode':mode,'K':len(memberships),'classTotal':sum(map(len,palettes)),
         'shared':len(shared),'sharedCommon':sum(L[1]==p0 for L in shared),'maxClasses':max(memberships.values()),
         'minPin':min(map(len,pinmaps)),'maxPin':max(map(len,pinmaps)),
         'pinsWithCrossClass':sum(bool(P) for P in pinshared),'crossPinLabels':sum(map(len,pinshared)),
         'crossPinCommon':sum(L[1]==p0 for P in pinshared for L in P),
         'spectrumGcd':str(allgcd),'subperiod':R2<Q*Q,'radiusSquared':str(R2),'pair':pair,
         'representativeEnergy':energy_rows}
    return row,edgecount,transport


def general_stress():
    scopes=checks=detchecks=0;max_energy=0
    for M,q,mask in itertools.product([5,9,15,23],[1,2,3,4,5,8,13,21,37,65,125],range(3)):
        A=[(x,y) for x,y in itertools.product(range(M),repeat=2)
           if mask==0 or (mask==1 and (x+2*y)%3!=0) or (mask==2 and (x*x+y)%7==0)]
        n=len(A);J=ceiling_log_sqrt(n);D2=2*(M-1)**2;q0=q//math.gcd(q,2)
        for rx,ry in [(1,0),(1,2),(2,3),(5,7),(q-1,q-1)]:
            if math.gcd(math.gcd(rx,ry),q)!=1:continue
            tx,ty=q*(M//2)+rx,q*(M//2)+ry
            groups=defaultdict(list)
            for x,y in A:
                groups[(q*x-tx)**2+(q*y-ty)**2].append((x,y))
            E=sum(len(g)**2 for g in groups.values());max_energy=max(max_energy,E)
            assert q0*(E-2*n)<=(6+48*J)*D2
            directions=set()
            for group in groups.values():
                for (x,y),(u,v) in itertools.combinations(group,2):
                    dx,dy=u-x,v-y;k=math.gcd(dx,dy);vx,vy=dx//k,dy//k
                    assert (tx*vx+ty*vy)%q0==0
                    assert 2*(tx*vx+ty*vy)==q*(2*(x*vx+y*vy)+k*(vx*vx+vy*vy))
                    directions.add((vx,vy));checks+=1
            if directions:
                wx,wy=min(directions,key=norm)
                for vx,vy in directions:
                    assert (wx*vy-wy*vx)%q0==0;detchecks+=1
            scopes+=1
    return {'scopes':scopes,'directionCertificates':checks,'determinantCertificates':detchecks,'maxEnergy':max_energy}


def main():
    out=[];edges=transport=0
    for M,k,p0,ps in CASES:
        rows=[]
        for mode in ['tile','interleave']:
            row,e,t=tile_case(M,k,p0,ps,mode);rows.append(row);edges+=e;transport+=t
        out.append({'M':M,'k':k,'p0':p0,'ps':ps,'n':M*M,'Q':str(p0*math.prod(ps)),'rows':rows})
    print(json.dumps({'cases':out,'completeMixedEdges':edges,'transportWitnesses':transport,'generalStress':general_stress()},indent=2))


if __name__=='__main__':
    main()
