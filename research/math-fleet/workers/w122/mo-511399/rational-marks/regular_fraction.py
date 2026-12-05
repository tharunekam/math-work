"""Enumerate all reduced input ratios of bounded numerator/denominator on regular triples."""
from collections import Counter,defaultdict
from functools import cache
import gzip,json,sys
from math import gcd,isqrt,prod
from pathlib import Path
from pell_fibers import factors,records

@cache
def divisors(n):
    cur=[1]
    for p,e in factors(n).items():cur=[d*p**j for d in cur for j in range(e+1)]
    return cur

@cache
def fact(n):return factors(n)

def norm_z(m,q,maxz):
    k=prod(p for p,e in fact(m).items() if e%2);h=abs(m-q)
    matched=set()
    for U,V in records(4*q*k,h,fact(h),2*q*maxz+m+q):
        z,r=divmod(U-m-q,2*q)
        if not r and 0<z<=maxz:matched.add(z)
    if maxz<=2000:
        direct={z for z in range(1,maxz+1) if isqrt(m*(z+1)*(m+q*z))**2==m*(z+1)*(m+q*z)}
        assert direct==matched,(m,q,direct^matched)
    return matched

def main(maxm,maxq,maxz,output):
    marks=defaultdict(dict);norms=visited=0
    for m in range(1,maxm+1):
        for q in range(1,maxq+1):
            if m==q or gcd(m,q)!=1:continue
            zs=norm_z(m,q,maxz);norms+=len(zs);ads=divisors(abs(m-q));visited+=1
            for z in zs:
                for x in divisors(z):
                    b=z//x
                    for a in ads:
                        if a==b:continue
                        t,s=divmod(q*x-(m-q)//a,m)
                        if s or t<=0 or t==x:continue
                        c=a+b+a*b*t;abc=(min(a,b),max(a,b),c)
                        root=isqrt(prod(1+j*x for j in abc));assert root*root==prod(1+j*x for j in abc)
                        marks[abc][x]=root
    if maxz<=150:
        direct=defaultdict(set)
        for a in range(1,max(maxm,maxq)):
            for b in range(1,maxz+1):
                if a==b:continue
                for x in range(1,maxz//b+1):
                    for t in range(1,(maxq*(1+a*x)-1)//a+1):
                        if t==x:continue
                        g=gcd(1+a*x,1+a*t)
                        if (1+a*x)//g>maxm or (1+a*t)//g>maxq:continue
                        c=a+b+a*b*t;v=(1+a*x)*(1+b*x)*(1+c*x)
                        if isqrt(v)**2==v:direct[min(a,b),max(a,b),c].add(x)
        assert set(direct)==set(marks) and all(direct[abc]==set(xs) for abc,xs in marks.items())
    hist=Counter(); nmodels=0
    with Path(output).open('w') as out:
        for abc,additional in sorted(marks.items()):
            a,b,c=abc;t=(c-a-b)//(a*b);y0=(1+a*t)*(1+b*t);assert y0*y0==prod(1+j*t for j in abc)
            additional[t]=y0;xs=sorted(additional.items());hist[len(xs)]+=1;nmodels+=1
            if len(xs)>=3:print(json.dumps([abc,t,xs],separators=(',',':')),file=out)
            if len(xs)>=6:print('SIX',abc,t,xs,flush=True)
    print('m,q,z',maxm,maxq,maxz,'reduced fractions',visited,'norm matches',norms,'coefficient triples',nmodels,'counts',dict(sorted(hist.items())),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:4]),sys.argv[4])
