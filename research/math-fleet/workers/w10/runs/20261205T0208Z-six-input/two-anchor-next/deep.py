"""Complete fixed-small-pair Pell projection, with certified factors for every squareclass."""
from functools import lru_cache
from math import gcd,isqrt,prod
from sympy import factorint,isprime
from enumerate_anchors import HERE
from pell_fibers import records


@lru_cache(maxsize=32768)
def certified_prime(p):
    if p<2**64:return bool(isprime(p))
    # For these inputs p<=10^24. Above the deterministic 64-bit test,
    # certify primes by the full factorization of p-1 (Lucas/Pocklington).
    if not isprime(p):return False
    fac=certified_factors(p-1)
    for q in fac:
        for u in range(2,1025):
            if pow(u,p-1,p)==1 and gcd(pow(u,(p-1)//q,p)-1,p)==1:break
        else:return False
    return True


@lru_cache(maxsize=16384)
def certified_factors(n):
    fac={int(p):int(e) for p,e in factorint(n).items()}
    if prod(p**e for p,e in fac.items())!=n or not all(e>0 and certified_prime(p) for p,e in fac.items()):
        raise ArithmeticError('could not certify factorization')
    return fac


def squareclasses(a,b,c):
    support=sorted(set(certified_factors(c-a))|set(certified_factors(c-b)))
    cpf=sorted(certified_factors(c))
    # c*x+1=d*w² implies (d,c)=1 and d a nonzero square mod all odd primes of c.
    rows=[(1,0)]
    for p in support:
        if c%p==0:continue
        mask=sum(1<<i for i,q in enumerate(cpf) if q>2 and pow(p%q,(q-1)//2,q)!=1)
        rows.extend([(p*d,v^mask) for d,v in rows])
    return support,cpf,[d for d,v in rows if v==0]


def project(a,b,c,bound,high_class_limit=None):
    support,cpf,ds=squareclasses(a,b,c)
    row=dict(abc=[a,b,c],bound=bound,support_prime_divisors=support,coefficient_prime_divisors=cpf,
             squareclasses=len(ds))
    if high_class_limit is not None and len(ds)>high_class_limit:
        return dict(row,status='incomplete_high_class_limit',limit=high_class_limit)
    out={};norms=0;k=b-a;fac=certified_factors(k)
    for d in ds:
        for U,V in records(a*b*d,k,fac,2*a*b*bound+a+b):
            norms+=1
            x,j=divmod(U-a-b,2*a*b)
            if j or not 1<=x<=bound:continue
            w,j=divmod(c*x+1,d)
            if j or isqrt(w)**2!=w:continue
            z=(1+a*x)*(1+b*x)*(1+c*x);y=isqrt(z);assert y*y==z
            out[x]=y
    return dict(row,status='completed',norm_records=norms,marks=sorted(out.items()))
