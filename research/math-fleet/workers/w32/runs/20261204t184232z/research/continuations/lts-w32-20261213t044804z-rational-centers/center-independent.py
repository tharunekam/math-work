"""Independent Cartesian replay of variable-valuation masks, and exact triangle sharpness."""
from collections import defaultdict
from itertools import product, combinations
from math import gcd, isqrt, prod
from fractions import Fraction
import json

POOLS=[[(2,1),(3,2),(6,1)],[(2,1),(10,1),(14,1)],[(2,1),(3,2),(4,1),(5,2),(6,1)],[(2,1),(3,2),(10,1),(14,1),(20,1)]]
CASES=[(0,0,1),(0,1,2),(1,0,2),(1,1,1),(2,1,1),(2,2,1),(3,1,1),(3,1,2)]
EXPECTED=[(16,28,4566316527490457412),(16,36,1470252248867888556),(72,592,14829037065276743212),(72,592,14829037065276743212),(48,163,15214486119584533773),(48,211,5208976993792581761),(32,140,11344723096231203106),(32,140,11344723096231203106),(416,12519,15689175274032125052),(416,15355,3769160074300181033),(160,3077,3850329665089922651),(160,3077,3850329665089922651),(416,13349,284666813215326002),(416,16441,5747891846905832467),(960,69296,12082805949779115136),(960,85212,15325726155509645992)]

def nm(z): return sum(x*x for x in z)
def xy(z,w): return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def cj(z): return z[0],-z[1]
def minus(z,w): return z[0]-w[0],z[1]-w[1]
def det(z,w): return z[0]*w[1]-z[1]*w[0]
def dist(z,w): return nm(z)+nm(w)-2*sum(a*b for a,b in zip(z,w))
def gp(z,k):
    out=(1,0)
    for _ in range(k): out=xy(out,z)
    return out

def mask(pool,d,mode,control):
    groups=defaultdict(list)
    for tag in product([(0,0),(1,0),(0,1),(1,1)], repeat=len(pool)):
        rad=tuple(a+b for a,b in tag)
        if rad.count(0)!=d or rad.count(2)!=d: continue
        z=(1,0)
        for p,(a,b) in zip(pool,tag): z=xy(z,xy(gp(p,a),gp(cj(p),b)))
        groups[rad].append((tag,z))
    A=[];B=[]
    for i,rad in enumerate(sorted(groups)):
        norms=([1] if i%3==0 else [2] if i%3==1 else [4,8]) if mode==1 else [1,2,9]
        U=[(x,y) for x,y in product(range(-3,4),repeat=2) if x*x+y*y in norms]
        group=groups[rad]
        for j,(tag,z) in enumerate(group):
            color=(j>=len(group)//2) if control else sum(a==0 and b==1 for a,b in tag)%2
            for u in U: (B if color else A).append((xy(z,u),tag,u,z))
    return A,B

def check_case(i,d,mode,control):
    pool=POOLS[i]; A,B=mask(pool,d,mode,control); assert len(A)==len(B) and len({a[0] for a in A+B})==2*len(A)
    S=set(); secants=triangles=0; maxsame=0; maxima=[]
    for C,D in ((A,B),(B,A)):
        maxfiber=0
        for pin,_,_,_ in C:
            fibers=defaultdict(list)
            for w,tag,u,z in D:
                L=dist(pin,w); S.add(L); fibers[L].append((tag,u,z))
            maxfiber=max(maxfiber,max(map(len,fibers.values())))
            for f in fibers.values():
                sub=defaultdict(list)
                for tag,u,z in f: sub[tag].append((u,z))
                for ff in sub.values():
                    maxsame=max(maxsame,len(ff))
                    if len(ff)<2:continue
                    z=ff[0][1]; center=xy(pin,cj(z)); den=nm(z); q=den//gcd(den,gcd(*center))
                    for (u,_),(v,_) in combinations(ff,2):
                        assert q*(nm(u)-nm(v))%2==0
                        secants+=1
                    for (u,_),(v,_),(w,_) in combinations(ff,3):
                        assert det(minus(v,u),minus(w,u))%(2*q)==0
                        triangles+=1
        maxima.append(maxfiber)
    roll=0
    for l in sorted(S):roll=(roll*1099511628211+l)%(2**64)
    return dict(pool=i,defects=d,mode=mode,control=control,n=len(A),K=len(S),roll=roll,secants=secants,triangles=triangles,maxSame=maxsame,maxima=maxima)

def compact_triangle(q):
    # W1=(a,1), W2=(b,c), with a odd and ac-b=2q.  Their circumcenter is H/q.
    s=isqrt(2*q); best=None
    for a in range(max(1,s-60),s+61):
        if a%2==0 or gcd(a*a+1,q)>1:continue
        for c in range(max(1,2*q//a-12),2*q//a+13):
            if gcd(c*(c-1),q)>1:continue
            b=a*c-2*q; X=(a,1);Y=(b,c)
            Hx=(nm(X)*c-nm(Y)); Hy=(a*nm(Y)-b*nm(X))
            assert Hx%4==Hy%4==0
            H=(Hx//4,Hy//4); assert gcd(nm(H),q)==1
            W=[(0,0),X,Y]; shift=tuple((max(w[i] for w in W)+min(w[i] for w in W))//2 for i in range(2))
            W=[minus(w,shift) for w in W]; H=minus(H,tuple(q*x for x in shift)); score=max(map(nm,W))
            if best is None or score<best[0]:best=(score,W,H)
    if best is None:
        W=[(0,-1),(0,1),(q,0)];H=((q*q-1)//2,0);best=(q*q,W,H)
    return best

def sharp(spec):
    k=J=E=(1,0);q=1
    for p,e,f,t in spec:
        assert (e!=f and min(e,f)==0) or t==0
        k=xy(k,xy(gp(p,e),gp(cj(p),f))); q*=nm(p)**max(e,f)
        if e>f:J=xy(J,gp(cj(p),e-f+t));E=xy(E,gp(cj(p),t))
        if f>e:J=xy(J,gp(p,f-e+t));E=xy(E,gp(p,t))
    assert xy(k,J)==xy((q,0),E)
    r2,W,H=compact_triangle(q);assert gcd(nm(H),q)==1
    h=xy(E,H);V=[xy(J,w) for w in W];B=[xy(k,v) for v in V]; A=[h,(h[0]+1,h[1]),(h[0],h[1]+1)]
    assert len(set(A+B))==6
    Ls=[dist(h,b) for b in B];assert len(set(Ls))==1
    cen=xy(h,cj(k));den=nm(k);assert den//gcd(den,gcd(*cen))==q
    D=abs(det(minus(V[1],V[0]),minus(V[2],V[0])));assert D==2*q*nm(J)
    for p,e,f,t in spec:
        P=nm(p);ell=Ls[0];v=0
        while ell%P==0:ell//=P;v+=1
        assert v==t
    S={dist(a,b) for a in A for b in B}
    return dict(spec=spec,q=q,J=J,Jnorm=nm(J),k=k,pin=h,targets=B,multiplier_targets=V,triangle_det=D,normalized_r2=r2,complete_K=len(S),labels=sorted(S))

if __name__=='__main__':
    rows=[check_case(i,d,m,c) for i,d,m in CASES for c in (False,True)]
    assert [(x['n'],x['K'],x['roll']) for x in rows]==EXPECTED
    specs=[ [((2,1),1,0,0)], [((2,1),2,0,1)], [((3,2),0,2,2)], [((2,1),2,1,0)], [((2,1),2,2,0)], [((2,1),1,0,1),((10,1),0,1,2)], [((3,2),2,0,3),((14,1),1,1,0)], [((2,1),2,1,0),((3,2),0,1,1),((10,1),1,0,1)], [((2,1),1,0,1),((3,2),1,1,0),((10,1),0,2,1),((14,1),2,0,0)], [((2,1),2,0,2),((3,2),1,1,0),((10,1),2,1,0),((14,1),1,0,1),((20,1),0,1,2)] ]
    print(json.dumps(dict(replay=rows,sharp=[sharp(s) for s in specs]),indent=2))
