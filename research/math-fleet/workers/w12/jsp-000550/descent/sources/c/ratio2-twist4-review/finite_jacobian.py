"""Independent unscaled odd-model Cantor arithmetic and extension point counts."""
from functools import lru_cache
from math import comb
import numpy as np

def jacobian(p):
    def trim(a):
        while a and not a[-1]:
            a.pop()
        return tuple(a)
    def add(a,b):
        return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p for i in range(max(len(a),len(b)))])
    def scale(a,d): return trim([v*d%p for v in a])
    def mul(a,b):
        if not a or not b: return ()
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): c[i+j]+=x*y
        return trim([x%p for x in c])
    def quo(a,b):
        n=len(a)-len(b)+1
        if n<=0: return (),a
        q=[0]*n;r=list(a);k=pow(b[-1],-1,p)
        while len(r)>=len(b):
            d=len(r)-len(b);c=r[-1]*k%p;q[d]=c
            for i,x in enumerate(b): r[i+d]=(r[i+d]-c*x)%p
            while r and not r[-1]: r.pop()
        return trim(q),tuple(r)
    def gcdex(a,b):
        s,t,sp,tp=(1,),(),(),(1,)
        while b:
            q,r=quo(a,b)
            a,b=b,r;s,sp=sp,add(s,scale(mul(q,sp),-1));t,tp=tp,add(t,scale(mul(q,tp),-1))
        d=pow(a[-1],-1,p)
        return scale(a,d),scale(s,d),scale(t,d)
    def exact(a,b):
        q,r=quo(a,b);assert not r
        return q
    def monic(a):return scale(a,pow(a[-1],-1,p))
    def evalp(a,t):
        v=0
        for x in a[::-1]:v=(v*t+x)%p
        return v
    f0=(36,32,0,-100,0,32,9)
    roots=[i for i in range(p) if not evalp(f0,i)]
    assert roots
    r=roots[-1]
    shifted=[sum(f0[j]*comb(j,i)*pow(r,j-i,p) for j in range(i,7))%p for i in range(7)]
    f=trim(shifted[::-1]);assert len(f)==6
    zero=((1,),())
    def neg(P):return P[0],scale(P[1],-1)
    def plus(P,Q):
        if P==zero:return Q
        if Q==zero:return P
        a,v=P;b,w=Q
        h,s,t=gcdex(a,b);g,h1,h2=gcdex(h,add(v,w))
        u=monic(exact(mul(a,b),mul(g,g)))
        n=add(mul(h1,add(mul(mul(s,a),w),mul(mul(t,b),v))),mul(h2,add(mul(v,w),f)))
        z=quo(exact(n,g),u)[1]
        while len(u)>3:
            u=monic(exact(add(f,scale(mul(z,z),-1)),u));z=quo(scale(z,-1),u)[1]
        assert not quo(add(f,scale(mul(z,z),-1)),u)[1]
        return u,z
    def times(P,n):
        R=zero
        while n:
            if n&1:R=plus(R,P)
            n//=2
            if n:P=plus(P,P)
        return R
    def point(t,z):
        if t==r:return zero
        s=0 if t==p else pow(t-r,-1,p)
        y=z if t==p else z*pow(s,3,p)%p
        assert evalp(f,s)==y*y%p
        return ((-s%p,1),trim([y%p]))
    sq={i*i%p:i for i in range(p)}
    ns=next(i for i in range(2,p) if i not in sq)
    char=np.array([0]+[1 if i in sq else -1 for i in range(1,p)])
    n1=p+2+sum(int(char[evalp(f0,i)]) for i in range(p))
    a=np.arange(p,dtype=np.int64); n2=p*p+2
    for b in range(p):
        x=np.zeros(p,dtype=np.int64);y=x.copy()
        for k in f0[::-1]:x,y=(x*a+ns*y*b+k)%p,(x*b+y*a)%p
        n2+=int(char[(x*x-ns*y*y)%p].sum())
    order=(n1*n1+n2)//2-p
    smooth=order
    for l in (2,3):
        while not smooth%l:smooth//=l
    cop=smooth;size=order//cop
    O=point(p,3)
    def Pminus(t,z):return plus(point(t,z),neg(O))
    def norm(t,z):return times(Pminus(t,z),cop)
    gens=[norm(t,z) for t,z in [(-1%p,9),(1,3),(2,30),(p,-3)]]
    allp=[zero];sett={zero}
    def enlarge(g):
        if g in sett:return
        cur=g;cos=[]
        while cur not in sett:cos.append(cur);cur=plus(cur,g)
        new=[plus(d,z) for d in allp for z in cos];allp.extend(new);sett.update(new);assert len(sett)==len(allp)
    for g in gens:enlarge(g)
    for t in range(p):
        if len(allp)==size:break
        v=evalp(f0,t)
        if v in sq:enlarge(norm(t,sq[v]))
    assert len(allp)==size,(p,len(allp),size)
    def reps(m):
        ker={times(x,m) for x in allp}
        idx={};abstract=[]
        for d in allp:
            if d in idx:continue
            i=len(abstract);abstract.append(d)
            for k in ker:idx[plus(d,k)]=i
        assert len(idx)==size
        @lru_cache(maxsize=None)
        def qadd(x,y):return idx[plus(abstract[x],abstract[y])]
        cols=[[idx[times(g,i)] for i in range(m)] for g in gens]
        def coord(v):
            return qadd(qadd(cols[0][v[0]],cols[1][v[1]]),qadd(cols[2][v[2]],cols[3][v[3]]))
        return coord,lambda t,z:idx[norm(t,z)]
    return order,reps
