"""Exact all-input search on z² slope fibers of the mixed Pell example."""
from itertools import product
from math import gcd, isqrt, prod
import json
import sys
from sympy import factorint, isprime, sqrt_mod


def factors(value):
    fs = {int(p): int(e) for p, e in factorint(value).items()}
    assert prod(p**e for p, e in fs.items()) == value
    assert all(isprime(p) for p in fs)
    return fs


def squarefree_choices(fs):
    choices = [1]
    for p in fs:
        choices += [d*p for d in choices]
    return sorted(choices)


def combine(s, m, t, n):
    if n == 1:
        return s
    return (s + m*((t-s)*pow(m, -1, n) % n)) % (m*n)


def records(D, k, k_factors, limit):
    """Generate positive solutions U²−D V²=k² with U≤limit."""
    h = isqrt(D)
    if h*h == D:
        factor_divisors = [1]
        for p,e in k_factors.items():
            factor_divisors = [f*p**i for f in factor_divisors for i in range(2*e+1)]
        for f in factor_divisors:
            e = k*k//f
            if e>f and (e+f)%2 == 0 and (e-f)%(2*h) == 0:
                U = (e+f)//2
                if U<=limit:
                    yield (U,(e-f)//(2*h))
        return
    vmax = isqrt((limit*limit-k*k)//D)
    tables = []
    for p,e in k_factors.items():
        table = [(1, [0])]
        for j in range(1,e+1):
            M=p**(2*j)
            roots=[int(t) for t in sqrt_mod(D,M,all_roots=True)]
            assert all((r*r-D)%M==0 for r in roots)
            if roots:
                table.append((M,roots))
        tables.append(table)
    for terms in product(*tables):
        M=prod(m for m,_ in terms)
        g=k//isqrt(M)
        vm=vmax//g
        if vm<=0:
            continue
        streams=[0]
        m=1
        for n,roots in terms:
            streams=[combine(s,m,t,n) for s in streams for t in roots]
            m*=n
        assert m==M
        for z in streams:
            assert (z*z-D)%M==0
            P,Q=-z,M
            pn,pm,qn,qm=0,1,1,0
            while True:
                a=(P+h+(Q<0))//Q
                p,q=a*pm+pn,a*qm+qn
                if q>vm:
                    break
                U=M*p+z*q
                if U>0 and U*g<=limit and U*U-D*q*q==M:
                    yield (g*U,g*q)
                P=a*Q-P
                assert (D-P*P)%Q==0
                Q=(D-P*P)//Q
                pn,pm,qn,qm=pm,p,qm,q


def fiber(z, W, bound):
    assert z%2 and W*W-27*z*z==1
    t=z*z
    a,b,c=(t-1)//4,(9*t-1)//4,t
    k=b-a
    assert k==2*t
    kfac=factors(k)
    zfac=factors(z)
    support=factors(abs((c-a)*(c-b)))
    choices=squarefree_choices(support)
    choices=[d for d in choices if all(pow(d,(p-1)//2,p)==1 for p in zfac)]
    out={}
    counts={}
    for d in choices:
        seen=0
        for U,V in records(a*b*d,k,kfac,2*a*b*bound+a+b):
            seen+=1
            s,r=divmod(U-a-b,2*a*b)
            if r or not 1<=s<=bound:
                continue
            v=1+c*s
            w,rem=divmod(v,d)
            if rem or isqrt(w)**2!=w:
                continue
            f=(1+a*s)*(1+b*s)*v
            y=isqrt(f)
            assert y*y==f
            out[s]=y
        counts[d]=seen
    return {'z':z,'W':W,'abc':[a,c,b],'limit':bound,'modulusFactors':kfac,
            'classSupportFactors':support,'normRecordCounts':counts,
            'marks':sorted(out.items())}


if __name__=='__main__':
    n=int(sys.argv[1])
    bound=10**int(sys.argv[2])
    z,W=5,26
    for i in range(n):
        print(json.dumps(fiber(z,W,bound)),flush=True)
        z,W=1351*z+260*W,7020*z+1351*W
