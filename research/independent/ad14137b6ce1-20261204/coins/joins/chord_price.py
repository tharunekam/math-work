"""Constant-time-in-phase exact rational chord bounds for wide dyadic bins."""
from collections import Counter
from functools import cache,lru_cache
from math import comb,isqrt


@lru_cache(maxsize=2000)
def volumes(w,m):
    out=[1];p=1;v=1
    for j in range(1,m+1):
        p=p*(w-j+1)//j if j<=w else 0
        v+=p;out.append(v)
    return out


@cache
def high_physical(n):
    """All candidate x<3B, plus the edge intersecting x<0.  Each pair is
    the exact high cost on two adjacent W-blocks.  There are at most three
    physical-B blocks because the real center is >=B and N<2A<4B.
    """
    # None signifies an empty old ball, on the negative x side.
    cnt=Counter({(None,0):1})
    for b in (0,1,2):
        for t in range(n):
            for k in range(n-t):
                cnt[b+k+t,b+k+1]+=comb(n-t-1,k)
        cnt[b+n,b+1]+=1
    return cnt


def data(s,m,l,w):
    assert 0<l<=w<s
    R=1<<(w-l);n=s-w
    V=volumes(w,m);T=volumes(w-1,m)
    rows=[];S1=0;S2=0
    for (a,b),num in high_physical(n).items():
        A=V[m-a] if a is not None and a<=m else 0
        B=V[m-b] if b<=m else 0
        if A==B==0:continue
        u=T[m-a] if a is not None and a<=m else 0
        v=T[m-b] if b<=m else 0
        S=R*A+(R-1)*(v-u)+max(B-A,0)
        assert min(A,B)*R<=S<=max(A,B)*R
        rows.append((A,B,S,num));S1+=num*S;S2+=num*((A+B)*S-R*A*B)
    return R,rows,S1,S2


def cover(s,m,l,w,bad):
    R,rows,S1,S2=data(s,m,l,w)
    if not bad:return S1,0
    K=2*bad;scale=64
    naive=S1+isqrt(2*K*S2)
    centered=(S1+isqrt((8*K+(4<<(s-l)))*S2))//2
    best=(min(naive,centered),None)
    p0=max(1,isqrt(scale*scale*S2//(2*K)))
    for x,y in ((1,2),(2,3),(4,5),(1,1),(5,4),(3,2),(2,1)):
        p=max(1,p0*x//y)
        def phi(b):
            t=(scale*b+p-1)//p
            return t*scale*b-p*t*(t-1)//2
        value=K*p
        for A,B,S,num in rows:
            fa=phi(A)
            upper=R*fa if A==B else R*fa+(S-R*A)*(phi(B)-fa)//(B-A)
            value+=num*upper
        value//=scale
        if value<best[0]:best=value,p
    return best


if __name__=='__main__':
    # Direct enumeration restricted to exactly the physical part used above.
    for s in range(5,10):
        for m in (2,3):
            E={0}
            for _ in range(m):E.update(v+(1<<i) for v in tuple(E) for i in range(s+1))
            for l in range(1,s-1):
                for w in range(l+1,s):
                    W=1<<w;D=1<<l
                    R,groups,S1,S2=data(s,m,l,w)
                    actual=[]
                    for j in range(-W//D,3*(1<<s)//D):
                        a=j*D
                        actual.append(max(sum(x<=v<x+W for v in E) for x in (a,a+D)))
                    assert S1==sum(actual) and S2>=sum(x*x for x in actual)
    print('Physical first moments exact, chord second moments bounded all enumerated windows.')
