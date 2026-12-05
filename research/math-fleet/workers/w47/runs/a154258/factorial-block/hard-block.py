"""Construct exact representations past the small-shift factorial barrier and certify all primes."""
import argparse
from functools import cache
from math import gcd,isqrt,lcm,prod
import json
from pathlib import Path


def fibonacci(height):
    f=[0,1]
    while f[-1]<=height:
        f.append(f[-1]+f[-2])
    return f


def build(c,h):
    from sympy import isprime,factorint
    period=lcm(*range(1,c+h+1))
    end=3*period
    f=fibonacci(end)
    shifts={}
    for s in range(2,len(f)):
        for t in range(2,len(f)):
            z=f[s]+f[t]**2
            if z<end and (f[s]%2 or f[t]%2):
                shifts.setdefault(z,(s,t))
    cert={}
    def add(p):
        if p<10000 or str(p) in cert: return
        rows=[]
        for q,e in sorted(factorint(p-1).items()):
            q,e=int(q),int(e)
            add(q)
            a=2
            while pow(a,p-1,p)!=1 or gcd(pow(a,(p-1)//q,p)-1,p)!=1:
                a+=1
            rows.append([str(q),e,str(a)])
        cert[str(p)]=rows
    witnesses=[]
    for n in range(end-h,end+1):
        z=next(z for z in sorted(shifts) if n-z>2 and (n-z)%2 and isprime(n-z))
        s,t=shifts[z]
        add(n-z)
        witnesses.append([str(n),str(n-z),s,t,str(z)])
    return dict(c=c,h=h,period=str(period),upper=str(end),witnesses=witnesses,lucas=cert)


def verify(d):
    c,h=d["c"],d["h"]
    M=lcm(*range(1,c+h+1))
    end=3*M
    assert M==int(d["period"]) and end==int(d["upper"]) and end>2*(c+h)
    f=fibonacci(end)
    @cache
    def prime(p):
        if p<10000:
            assert p>=2 and all(p%i for i in range(2,isqrt(p)+1))
            return
        rows=[(int(q),e,int(a)) for q,e,a in d["lucas"][str(p)]]
        assert len(rows)==len({q for q,e,a in rows}) and prod(q**e for q,e,a in rows)==p-1
        for q,e,a in rows:
            assert 2<=q<p and e>=1 and 2<=a<p
            prime(q)
            assert pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1
    assert len(d["witnesses"])==h+1
    for n,(ns,ps,s,t,zs) in zip(range(end-h,end+1),d["witnesses"]):
        p,z=int(ps),int(zs)
        assert int(ns)==n and s>=2 and t>=2 and ((f[s]%2) or (f[t]%2))
        assert z==f[s]+f[t]**2 and z>c and p>2 and p%2 and p+z==n
        prime(p)
        for shift in range(2,c+1):
            divisor=end-n+shift
            assert 2<=divisor<=c+h and (n-shift)%divisor==0 and n-shift>divisor
    print(json.dumps(dict(lower=str(end-h),upper=str(end),count=h+1,all_shifts_through=c,
                          minimum_used_shift=min(int(w[-1]) for w in d["witnesses"]),
                          verified_prime_nodes=prime.cache_info().currsize)))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",type=Path)
    parser.add_argument("--generate",nargs=2,type=int)
    a=parser.parse_args()
    if a.generate:
        a.file.write_text(json.dumps(build(*a.generate),indent=2)+"\n")
    verify(json.loads(a.file.read_text()))
