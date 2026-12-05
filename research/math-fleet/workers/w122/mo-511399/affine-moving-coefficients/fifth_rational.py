"""All-height specialization for rational distinguished slopes in (1,3)."""
import json,gzip,sys
from pathlib import Path
from math import gcd,isqrt
from collections import Counter
from fractions import Fraction as F
from sympy import symbols, cancel, Poly, lambdify
from fifth_res import S,W,L,num,pell,square

U,D,H=symbols('u d h')
def homog(V):
    return cancel(V.subs({S:U/D,W:D**2*H/2}))
N=lambdify((U,D,H),homog(32*num)*D**2,'math') if False else lambdify((U,D,H),cancel(homog(32*num)*D**2),'math')
a=U**3*(U-2*D)*(U+D);b=-2*U*(U-2*D)*(2*U+D);c=4*(U-D)
assert cancel(homog(4*L)*D-a*H**2-b*H-c)==0
def odd(x):
    return abs(x)//(abs(x)&-abs(x))
def run(u,d,limit=0):
    assert 1<d and d<u<3*d and u!=2*d and gcd(u,d)==1
    A=u**3*(u-2*d)*(u+d);B=-2*u*(u-2*d)*(2*u+d);C=4*(u-d)
    M=16384*(d//odd(d))**4*(u//odd(u))**12*(u-d)**3*(u+d)**4*(u**3-u*u*d-u*d*d-d**3)**2
    hmax=(abs(B)+isqrt(B*B+4*abs(A)*(M+abs(C))))//(2*abs(A))
    pp=(u-d)*(u+3*d);disc=(u*u-d*d)*(u*u+4*u*d-d*d)
    assert disc>4 and pp*pp+8*d**3*(u-d)==disc
    norm=-128*d**3*(u-d)
    Xmax=disc*hmax+4*abs(pp)
    z=isqrt(disc)
    if z*z==disc:
        from sympy import divisors
        sols=set()
        for e in map(int,divisors(abs(norm))):
            f=norm//e
            if (e+f)%2==0 and (e-f)%(2*z)==0:
                x,y=abs(e+f)//2,abs(e-f)//(2*z)
                if x<=Xmax:sols.add((x,y))
    else:sols=pell(disc,norm,Xmax)
    hs=set()
    for x,y in sols:
        for xx in {x,-x}:
            hh,mod=divmod(xx+4*pp,disc)
            if mod==0 and 0<hh<=hmax:hs.add((hh,y))
    if limit:
        expected=set()
        for h in range(1,min(limit,hmax)+1):
            y=square(disc*h*h-8*pp*h+16)
            if y is not None:expected.add((h,y))
        assert {x for x in hs if x[0]<=limit}==expected,(u,d,hs,expected)
    models=[]
    s=F(u,d)
    for h,Y in sorted(hs):
        w=F(d*d*h,2);v=(s-1)*w
        b=s*s*(s+1)*w-2*s-1;c=1+v*b
        if v<2 or b<=1 or b.denominator>1 or v.denominator>1:continue
        y=F(Y,2); tot=(s+1)*(s*s+2*s-1)*w-2*s-4
        marks=sorted({v-1,s*s*v-2*s+1,(tot+(s+1)*y)/2,(tot-(s+1)*y)/2})
        if len(marks)!=4 or marks[0]<=0 or any(z.denominator>1 for z in marks):continue
        b,c=int(b),int(c);marks=list(map(int,marks))
        assert all(square((1+x)*(1+b*x)*(1+c*x)) is not None for x in marks)
        ll=A*h*h+B*h+C
        if not ll:models.append([h,Y,int(v),b,'infinity']);continue
        n=N(u,d,h); assert isinstance(n,int)
        x,r=divmod(n,2*ll*ll)
        if r:models.append([h,Y,int(v),b,None]);continue
        assert M%ll==0
        if x>0:assert square((1+x)*(1+b*x)*(1+c*x)) is not None
        models.append([h,Y,int(v),b,x,marks])
    return [u,d,hmax,len(hs),models]
if __name__=='__main__':
    limit=int(sys.argv[1])
    stats=Counter();new=[]
    with gzip.open(sys.argv[2],'wt') as f:
        for d in range(2,limit+1):
            for u in range(d+1,3*d):
                if gcd(u,d)!=1:continue
                row=run(u,d,100 if d<=40 else 0)
                print(json.dumps(row,separators=(',',':')),file=f)
                stats['slopes']+=1;stats['conic_specializations']+=row[3];stats['coefficients']+=len(row[4])
                for h,Y,v,b,x,*rest in row[4]:
                    if isinstance(x,int):
                        stats['integral_H']+=1
                        if x>0 and x not in rest[0]:
                            rec=[u,d,h,Y,v,b,x,rest[0]];new.append(rec);print('NEW FIFTH',rec,flush=True)
            if d%10==0:print('DENOMINATOR',d,dict(stats),flush=True)
    print(json.dumps({'max_denominator':limit,'stats':dict(stats),'new_positive':new},sort_keys=True))
