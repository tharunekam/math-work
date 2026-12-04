"""All square-anchor triads with a square ratio of two positive pair marks."""
from functools import lru_cache
from math import gcd, isqrt, prod
from sympy import factorint
import json
import sys


@lru_cache(maxsize=200000)
def divisors(n):
    ds=[1]
    for p,e in factorint(n).items():
        ds=[q*int(p)**j for q in ds for j in range(int(e)+1)]
    return ds


def crt(a,m,b,n):
    g=gcd(m,n)
    if (b-a)%g:
        return None
    k=n//g
    v=0 if k==1 else (b-a)//g*pow(m//g,-1,k)%k
    return (a+m*v)%(m*k),m*k


def solve(H):
    tested=0
    adm=0
    searched=0
    deeds=0
    marks={}
    for d in range(1,2*H+1):
        if any(d%(p*p)==0 for p in range(2,isqrt(d)+1)):
            continue
        lim=isqrt(2*H//d)
        for m in range(1,lim+1):
            x=d*m*m
            for n in range(m+1,lim+1):
                y=d*n*n
                for h in range(max(-H,y-H),min(H,x+H)+1):
                    a,b=x-h,y-h
                    K=[a,b,h]
                    if 0 in K or len(set(K))<3:
                        continue
                    tested+=1
                    c=crt(a%(a*a),a*a,b%(b*b),b*b)
                    if c is None:
                        continue
                    q=crt(*c,h%(h*h),h*h)
                    if q is None:
                        continue
                    adm+=1
                    V,L=q
                    low=max(0,*K)+1
                    V+=((low-V+L-1)//L)*L
                    N=(n*n-m*m)*((h-x-y)**2-2*x*y)
                    assert N!=0 and N==n*n*b*(b-x)-m*m*a*(a-y)
                    bound=((abs(N)+1)**2//(4*n*n)-b*(b-x))//x
                    if V>bound:
                        continue
                    searched+=1
                    if (bound-V)//L<80:
                        Ds=range(V,bound+1,L)
                    else:
                        Ds=set()
                        for f0 in divisors(abs(N)):
                            for f in (f0,-f0):
                                e=N//f
                                if (e+f)%(2*n) or (e-f)%(2*m):
                                    continue
                                r=(e+f)//(2*n)
                                D,rem=divmod(r*r-b*(b-x),x)
                                if not rem and D>=V and (D-V)%L==0:
                                    Ds.add(D)
                    for D in Ds:
                        deeds+=1
                        abc=[(D-k)//(k*k) for k in K]
                        if len(set(abc))<3:
                            continue
                        f1=b*b+x*(D-b)
                        f2=a*a+y*(D-a)
                        if isqrt(f1)**2!=f1 or isqrt(f2)**2!=f2:
                            continue
                        xs={x,y,4*D}
                        if a+b>0:
                            f3=h*h+(a+b)*(D-h)
                            if isqrt(f3)**2==f3:
                                xs.add(a+b)
                        g=gcd(gcd(*abc[:2]),abc[2])
                        abc=tuple(sorted(v//g for v in abc))
                        record=marks.setdefault(abc,dict(abc=abc,raw=[],inputs={}))
                        record['raw'].append([K,D])
                        for s in xs:
                            u=s*g
                            f=prod(1+c*u for c in abc)
                            v=isqrt(f)
                            assert v*v==f
                            record['inputs'][u]=v
    return dict(H=H,signedTriads=tested,CRTCompatible=adm,nonempty=searched,
                DvaluesTested=deeds,records=list(marks.values()))


if __name__=='__main__':
    print(json.dumps(solve(int(sys.argv[1]))))
