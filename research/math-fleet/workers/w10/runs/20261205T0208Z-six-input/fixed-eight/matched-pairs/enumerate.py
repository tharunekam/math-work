"""Determine every positive third coefficient for each supplied collision pair."""
from collections import Counter,defaultdict
from itertools import combinations
from functools import cache
from math import gcd,isqrt,prod
from pathlib import Path
import argparse,json

@cache
def factors(n):
    assert n>=1
    rem=n;p=2;v={}
    while p*p<=rem:
        if rem%p==0:
            e=0
            while rem%p==0:rem//=p;e+=1
            v[p]=e
        p=3 if p==2 else p+2
    if rem>1:v[rem]=1
    assert prod(p**e for p,e in v.items())==n
    return v
def divisors(f):
    d=[1]
    for p,e in sorted(f.items()):
        fresh=[];power=1
        for _ in range(e+1):fresh.extend(a*power for a in d);power*=p
        d=fresh
    return d
def A(x):return (x+1)*(8*x+1)
def solve(x,y,d):
    X=x*A(x);Y=y*A(y)
    for m in [X,Y]:
        assert m%d==0 and isqrt(m//d)**2==m//d
    u,v=isqrt(X//d),isqrt(Y//d);g=gcd(u,v);q,p=u//g,v//g
    D=p*p*A(x)-q*q*A(y)
    assert x*D==q*q*A(y)*(y-x) and D>0
    # Avoid factoring a potentially large q by using the certified prime support
    # of x*A(x). All trial-divided operands remain <=8*max(x,y)+1.
    qf={};z=q
    for l in sorted(set(factors(x))|set(factors(x+1))|set(factors(8*x+1))):
        while z%l==0:qf[l]=qf.get(l,0)+1;z//=l
    assert z==1
    fs=Counter({l:2*e for l,e in qf.items()})
    for k in [y+1,8*y+1,y-x]:fs.update(factors(k))
    fs.subtract(factors(x))
    assert min(fs.values(),default=0)>=0
    fs={k:v for k,v in fs.items() if v}
    assert prod(k**v for k,v in fs.items())==D
    ds=divisors(fs);solutions=[]
    for U in ds:
        V=D//U
        if V<=U:continue
        if (U+V)%(2*p) or (V-U)%(2*q):continue
        a=(U+V)//(2*p);b=(V-U)//(2*q)
        den=x*A(x);num=a*a-A(x)
        if num<=0 or num%den:continue
        c=num//den
        assert A(x)*(1+c*x)==a*a and A(y)*(1+c*y)==b*b
        solutions.append((c,a,b,U,V))
    return dict(x=x,y=y,kernel=d,p=p,q=q,D=D,factors=fs,divisors=len(ds),solutions=sorted(solutions))

if __name__=='__main__':
    arg=argparse.ArgumentParser();arg.add_argument('groupfile',type=Path);arg.add_argument('output',type=Path);o=arg.parse_args()
    eq=[];part=[];eight=[];byc=defaultdict(set)
    for line in o.groupfile.read_text().splitlines():
        hi,lo,*xs=map(int,line.split());d=(hi<<64)+lo
        for x,y in combinations(xs,2):
            if y==8*x:eight.append((x,y));continue
            r=solve(x,y,d);part.append(r)
            for c,a,b,_,_ in r['solutions']:
                if c not in [1,8]:byc[c].update([x,y])
    result={'groups':len(o.groupfile.read_text().splitlines()),'pairs_excluded_y_eq_8x':eight,'pairs':part,'models':{c:sorted(xs) for c,xs in sorted(byc.items())}}
    o.output.write_text(json.dumps(result,indent=2)+'\n')
    print('groups',result['groups'],'eligible pairs',len(part),'models',result['models'])
