from fractions import Fraction as Q
from itertools import combinations,product
from math import prod,isqrt,gcd,lcm
from sympy import primerange,factorint
import json
labels=[8,10,13,17,26,65]
def field_model(labels):
    rs=[Q(1,k*k) for k in labels]; c=prod(1-r for r in rs)
    if len(rs)==5:
        a=c
        roots=[a*r for r in rs]
        change=lambda d:a*d
    else:
        a=c*prod(rs[0]-r for r in rs[1:])
        roots=[-a/(rs[0]-r) for r in rs[1:]]
        change=lambda d:a/(d-rs[0])
    points=[]
    for d in [Q(1),Q(67,4225)]:
        x=change(d);f=prod(x-r for r in roots)
        y=Q(isqrt(f.numerator),isqrt(f.denominator));assert y*y==f
        points.append((x,y))
    return roots,points

def reduction(p,rs,points):
    def mod(x):
        return x.numerator*pow(x.denominator,-1,p)%p
    if any(x.denominator%p==0 for x in rs) or any(x.denominator%p==0 for P in points for x in P):return None
    roots=list(map(mod,rs))
    if len(set(roots))!=5:return None
    def clean(f):
        z=[v%p for v in f]
        while z and not z[-1]:z.pop()
        return tuple(z)
    def plus(a,b,sign=1):
        z=list(a)+(max(0,len(b)-len(a)))*[0]
        for i,v in enumerate(b):z[i]+=sign*v
        return clean(z)
    def mul(a,b):
        if not a or not b:return ()
        z=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):z[i+j]+=x*y
        return clean(z)
    def dm(a,b):
        assert b
        z=list(a);q=[0]*max(0,len(a)-len(b)+1);ib=pow(b[-1],-1,p)
        while len(z)>=len(b):
            i=len(z)-len(b);v=z[-1]*ib%p;q[i]=v
            for j,c in enumerate(b):z[i+j]=(z[i+j]-v*c)%p
            while z and not z[-1]:z.pop()
        return clean(q),tuple(z)
    def divide(a,b):
        q,r=dm(a,b);assert not r
        return q
    def eg(a,b):
        x,y,s,t=(1,),(),(),(1,)
        while b:
            q,r=dm(a,b);a,b=b,r;x,s=s,plus(x,mul(q,s),-1);y,t=t,plus(y,mul(q,t),-1)
        c=(pow(a[-1],-1,p),)
        return mul(a,c),mul(x,c),mul(y,c)
    f=(1,)
    for r in roots:f=mul(f,(-r,1))
    O=((1,),())
    def add(P,R):
        u,v=P;w,z=R
        h,a,b=eg(u,w);d,k,l=eg(h,plus(v,z))
        U=divide(mul(u,w),mul(d,d))
        L=plus(mul(mul(a,u),z),mul(mul(b,w),v))
        T=plus(mul(k,L),mul(l,plus(mul(v,z),f)))
        V=dm(divide(T,d),U)[1]
        assert not dm(plus(f,mul(V,V),-1),U)[1]
        while len(U)>3:
            U=divide(plus(f,mul(V,V),-1),U)
            U=mul(U,(pow(U[-1],-1,p),))
            V=dm(mul((-1,),V),U)[1]
        return U,V
    def m(k,P):
        R=O
        while k:
            if k&1:R=add(R,P)
            k//=2
            if k:P=add(P,P)
        return R
    chi=[-1]*p;chi[0]=0
    for y in range(1,p):chi[y*y%p]=1
    e=next(i for i in range(p) if chi[i]==-1)
    N1=p+1+sum(chi[prod(x-r for r in roots)%p] for x in range(p))
    N2=p*p+1+sum(chi[prod((a-r)**2-e*b*b for r in roots)%p] for a in range(p) for b in range(p))
    N=(N1*N1+N2)//2-p
    if N%5:return N,None
    image=[]
    for x,y in points:
        P=(clean((-mod(x),1)),clean((mod(y),)))
        v=m(N//5,P);assert m(5,v)==O
        image.append([m(i,v) for i in range(5)])
    kernel=[(i,j) for i,j in product(range(5),repeat=2) if add(image[0][i],image[1][j])==O]
    return N,kernel

def certificate(inds):
    rs,points=field_model(inds);survive=set(product(range(5),repeat=2));w=[];no5=None
    for p in primerange(7,800):
        v=reduction(int(p),rs,points)
        if v is None:continue
        N,k=v
        if k is None:
            if no5 is None:no5=[p,N]
        else:
            t=survive.intersection(k)
            if t!=survive:w.append([p,N,k]);survive=t
        if no5 and len(survive)==1:break
    return dict(indices=inds,no5=no5,witnesses=w,kernel=sorted(survive))

def elliptic_models():
    rows=[]
    for inds in list(combinations(labels,3))+list(combinations(labels,4)):
        r=[Q(1,k*k) for k in inds];C=prod(1-u for u in r)
        if len(inds)==4:
            A=C*prod(r[0]-u for u in r[1:])
            old=sorted(-A/(r[0]-u) for u in r[1:])
            change=lambda d:A/(d-r[0])
        else:
            old=sorted(C*u for u in r)
            change=lambda d:C*d
        dif=[x-old[0] for x in old]
        den=lcm(*(x.denominator for x in dif))
        ints=[int(x*den**2) for x in dif];g=gcd(ints[1],ints[2])
        sh=prod(p**(e//2) for p,e in factorint(g).items())
        roots=[x//sh**2 for x in ints]
        pts=[]
        for md in (Q(1),Q(67,4225)):
            x=(change(md)-old[0])*Q(den,sh)**2
            w=prod(x-u for u in roots)
            n,d=isqrt(w.numerator),isqrt(w.denominator)
            assert n*n==w.numerator and d*d==w.denominator
            z=isqrt(x.denominator)
            assert z*z==x.denominator and z**3==d
            pts.append(list(map(str,(x.numerator,n,z))))
        rows.append(dict(indices=inds,roots=list(map(str,roots)),pts=pts))
    return rows

def elliptic_reduction(r,p):
    _,a,b=map(int,r['roots']);a%=p;b%=p
    if a*b*(a-b)%p==0:return None
    squares={j*j%p for j in range(1,p)}
    N=1
    for x in range(p):
        t=x*(x-a)*(x-b)%p
        N+=1 if not t else 2*int(t in squares)
    if N%5:return N,None
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;z,w=Q
        if x==z:
            if (y+w)%p==0:return None
            h=(3*x*x-2*(a+b)*x+a*b)*pow(2*y,-1,p)%p
        else:h=(w-y)*pow(z-x,-1,p)%p
        u=(h*h+a+b-x-z)%p
        return u,(h*(x-u)-y)%p
    def mul(k,P):
        R=None
        while k:
            if k%2:R=add(R,P)
            k//=2
            if k:P=add(P,P)
        return R
    image=[]
    for point in r['pts']:
        x,y,z=map(int,point)
        P=None if z%p==0 else (x*pow(z,-2,p)%p,y*pow(z,-3,p)%p)
        R=mul(N//5,P)
        assert mul(5,R) is None
        image.append([mul(k,R) for k in range(5)])
    return N,[(i,j) for i,j in product(range(5),repeat=2) if add(image[0][i],image[1][j]) is None]

def elliptic_certificate(r):
    s=set(product(range(5),repeat=2));w=[];no5=None
    for p in primerange(7,800):
        v=elliptic_reduction(r,int(p))
        if v is None:continue
        N,k=v
        if k is None:
            if no5 is None:no5=[p,N]
        else:
            t=s.intersection(k)
            if t!=s:w.append([p,N,k]);s=t
        if no5 and len(s)==1:break
    assert no5 and s=={(0,0)}
    return dict(indices=r['indices'],no5=no5,witnesses=w)

elliptic=[elliptic_certificate(r) for r in elliptic_models()]
genus_two=[certificate(inds) for inds in [*combinations(labels,5),labels]]
assert len(elliptic)==35 and len(genus_two)==7
assert all(r['no5'] and r['kernel']==[(0,0)] for r in genus_two)
assert max(p for r in elliptic+genus_two for p,n,k in r['witnesses'])<=139
print(json.dumps(dict(genus=49,jacobianRankLower=84,elliptic=elliptic,genusTwo=genus_two)))
