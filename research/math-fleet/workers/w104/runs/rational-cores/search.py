"""Bound the constants of a triple of sheets of the folded positive rational derivative."""
import argparse
from collections import Counter
from math import gcd,lcm
from pathlib import Path
from functools import cache
import json,runpy

def binary_power(x,e,mul):
    ans=1
    while e:
        if e&1:ans=mul(ans,x)
        x=mul(x,x);e>>=1
    return ans

def half_dickson(j):
    x,y=0,2
    for _ in range(1,j):x,y=y,(y<<1)^x
    assert y&3==2
    return sum(1<<((i-1)//2) for i in range(1,y.bit_length(),2) if y>>i&1)

def polys(a,b,S):
    u=binary_power(half_dickson(a),b,S['mul'])<<((b-a)//2)
    v=binary_power(half_dickson(b),a,S['mul'])
    assert S['pgcd'](u,v)==1 and u.bit_length()==v.bit_length()==1+a*(b-1)//2
    return u,v

def pull(h,u,v,S):
    e=h.bit_length()-1
    out=0
    for i in range(e+1):
        if h>>i&1:
            out^=S['mul'](binary_power(u,i,S['mul']),binary_power(v,e-i,S['mul']))
    return out

def bounds(a,b,hs,S):
    u,v=polys(a,b,S);K=u.bit_length()-1
    c=0;splits=[];tests=[]
    best=0;selected=None
    for h in hs:
        e=h.bit_length()-1
        f=pull(h,u,v,S)
        if f.bit_length()!=K*e+1 or S['pgcd'](f,S['deriv'](f))!=1:continue
        degrees=Counter(S['ddf'](f))
        assert all(i%e==0 for i in degrees) and sum(i*k for i,k in degrees.items())==K*e
        tests.append((h,e,degrees))
        l=lcm(*degrees)
        new=gcd(c,l)
        if new!=c:splits.append(dict(h=h,degrees=degrees))
        c=new
        for test,ee,ds in tests:
            good={i:k for i,k in ds.items() if gcd(i,c)==1}
            k=sum(i*cnt for i,cnt in good.items())//ee
            if k>best:
                best=k;selected=dict(h=test,degrees=good)
        if best>=3:break
    return dict(a=a,b=b,degree=K,constant_bound=c,full=splits,selected=selected,count=best)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('helpers',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--limit',type=int,default=31);p.add_argument('--h',type=int,default=6)
    args=p.parse_args();S=runpy.run_path(str(args.helpers))
    hs=[h for h in S['inputs'](args.h) if h.bit_length()>2]
    rows=[]
    for a in range(5,args.limit,2):
        for b in range(a+2,args.limit+1,2):
            if gcd(a*b,3)!=1 or gcd(a,b)!=1:continue
            r=bounds(a,b,hs,S);rows.append(r)
            print(a,b,r['degree'],r['constant_bound'],r['count'],flush=True)
            args.output.write_text(json.dumps(rows,separators=(',',':'))+'\n')
