"""Verify, using only integer arithmetic, the exhibited prime and all-shift sieve limitation.
Usage: python verify_prime_predecessor.py
The Gaussian norm-one order argument is proved in PRIME_PREDECESSOR_BARRIER.md.
"""
from functools import reduce
from math import gcd, isqrt, prod
from pathlib import Path
import json


def mul(x,y,m):
    a,b=x; c,d=y
    return ((a*c-b*d)%m,(a*d+b*c)%m)


def power(x,k,m):
    y=(1,0)
    while k:
        if k%2: y=mul(y,x,m)
        x=mul(x,x,m); k//=2
    return y


def gaussian_unit(t,m):
    e=pow(t*t+1,-1,m)
    z=((t*t-1)*e % m,2*t*e % m)
    if (z[0]*z[0]+z[1]*z[1])%m != 1:
        raise ValueError("invalid norm")
    return z


def require(test,statement):
    if not test: raise ValueError(statement)


def verify(c):
    ps=(2,3,5,7,11,13); a=int(c["exponent"])
    m=prod(ps); F=m**a
    n=int(c["endpoint"]); p=n-1
    require(a>=3 and n%F==0 and n%360360==0,"wheel and depth")
    require(p>2 and p%2==1 and F>isqrt(p)+1,"order bound")
    for q in ps:
        t=int(c["gaussian_parameters"][str(q)])
        z=gaussian_unit(t,p)
        require(power(z,n,p)==(1,0),"order divides n")
        re,im=power(z,n//q,p)
        require(gcd(p,gcd(re-1,im))==1,"nonidentity modulo every prime divisor")
    require(2*(1+n.bit_length())**len(ps)<=2**a,"all-shift smooth count")
    require(n%2==0 and (n-2)%(2*17*19)==0 and n>2,"explicit shift two")
    return dict(endpoint=str(n),prime_predecessor=str(p),bit_length=n.bit_length(),
                verified_prime=True,deterministic_integer_replay=True,
                tested_prime_alphabet=list(ps),all_smooth_shift_budgets_pass=True,
                genuine_shift_one_pass=True,genuine_shift_two_divisor_lower_bound=8,
                genuine_shift_two_budget=4,full_root_witness=False)


if __name__=="__main__":
    path=Path(__file__).with_name("PRIME_PREDECESSOR_CERTIFICATE.json")
    print(json.dumps(verify(json.loads(path.read_text())),indent=2))
