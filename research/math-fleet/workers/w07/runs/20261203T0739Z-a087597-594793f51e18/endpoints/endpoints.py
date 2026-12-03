"""Endpoint filters for a rational affine index. Run with --help for scan bounds."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,isqrt
import argparse,json


def differences(n):
    s=str(n)
    return int(''.join(str(abs(int(x)-int(y))) for x,y in zip(s,s[1:])) or '0')


@lru_cache(maxsize=None)
def real_tail(last, rem, q):
    seen={}
    places=0
    total=0
    while (last,rem) not in seen:
        seen[last,rem]=(places,total)
        digit,rem=divmod(rem*10,q)
        total=10*total+abs(last-digit)
        last=digit
        places+=1
    i,previous=seen[last,rem]
    return F(total-previous,10**i*(10**(places-i)-1))


def real_endpoint(a,c):
    m=a*a
    q=2*c*c
    scale=1
    while m<q:
        m*=10
        scale*=10
    head,rem=divmod(m,q)
    return (differences(head)+real_tail(head%10,rem,q))/scale


def digitstep(m,q):
    d=(m*(q%10))%10 if q%10 in (1,9) else (m*pow(q,-1,10))%10
    return d,(m-q*d)//10


@lru_cache(maxsize=None)
def adic_tail(m,q):
    value=0
    power=1
    seen={}
    while m not in seen:
        seen[m]=(power,value)
        d,n=digitstep(m,q)
        e,_=digitstep(n,q)
        value+=abs(d-e)*power
        m=n
        power*=10
    old_power,old=seen[m]
    ratio=power//old_power
    return F(value-ratio*old,1-ratio)


def adic_endpoint(b,c):
    q=c*c
    m=b*(b+c)//2
    value=0
    power=1
    while not -q<=m<=0:
        d,n=digitstep(m,q)
        e,_=digitstep(n,q)
        value+=abs(d-e)*power
        m=n
        power*=10
    return value+power*adic_tail(m,q)


def root(x):
    if x<0:return None
    n,d=x.numerator,x.denominator
    i,j=isqrt(n),isqrt(d)
    return F(i,j) if i*i==n and j*j==d else None


def verify_endpoints():
    for a,c in [(1,3),(7,3),(31,9),(18,11),(112,37),(392,99)]:
        b=-a
        z=10**300
        v=real_endpoint(a,c)
        rat=F(a*z+b,c)
        if rat.denominator!=1:continue
        n=int(rat)
        m=n*(n+1)//2
        val=differences(m)
        assert abs(F(val,z*z)-v)<F(1,10**250),(a,c,v)
        t=adic_endpoint(b,c)
        assert (val*t.denominator-t.numerator)%10**250==0,(a,c,t)


def candidates(c,abound,bbound):
    alist=[]
    blist=[]
    for a in range(1,abound+1):
        if gcd(a,c)!=1 or a%10==0:continue
        z=root(8*real_endpoint(a,c))
        if z is not None:alist.append((a,str(z)))
    for b in range(-(c//2),bbound+1):
        if gcd(b,c)!=1:continue
        z=root(1+8*adic_endpoint(b,c))
        if z is not None:blist.append((b,str(z)))
    print(c,len(alist),len(blist),'nonzero leading',sum(x[1]!='0' for x in alist),
          'head',alist[:8],blist[:8],flush=True)
    return {'c':c,'a':alist,'b':blist}


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('moduli',nargs='*',type=int,default=[3,9,11,33,99])
    p.add_argument('--amax',type=int,default=10000)
    p.add_argument('--bmax',type=int,default=10000)
    p.add_argument('--out',required=True)
    args=p.parse_args()
    verify_endpoints()
    rows=[]
    for c in args.moduli:
        assert c>1 and gcd(c,10)==1
        rows.append(candidates(c,args.amax,args.bmax))
        with open(args.out,'w') as f:json.dump(rows,f)
