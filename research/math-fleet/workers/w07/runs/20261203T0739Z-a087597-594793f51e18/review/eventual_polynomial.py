"""Construct the exact eventual digit-difference polynomial of T_(P(10^k)/3)."""
import argparse
import json
from fractions import Fraction as F
from math import isqrt


def evaluate(coefficients,x):
    value=0
    for a in reversed(coefficients):
        value=value*x+a
    return value


def numerator(p):
    f=[0]*(2*len(p)-1)
    for i,a in enumerate(p):
        f[i]+=3*a
        for j,b in enumerate(p):
            f[i+j]+=a*b
    return f


def difference(value):
    digits=str(value)
    return int("".join(str(abs(ord(a)-ord(b))) for a,b in zip(digits,digits[1:])) or "0")


def trim(p):
    while len(p)>1 and not p[-1]:
        p.pop()
    return p


def construct(p):
    if not p or p[-1]<=0 or sum(p)%3:
        raise ValueError("P must have positive leading term and P(1) divisible by three")
    f=numerator(p)
    L=len(str(sum(abs(x) for x in f)+18))
    k=L+4
    z=10**k
    n=evaluate(p,z)//3
    m=n*(n+1)//2
    word=str(m)[::-1]
    q=[F(0)]*(len(f)+1)
    for j,(a,b) in enumerate(zip(word,word[1:])):
        t=abs(ord(a)-ord(b))
        if not t:
            continue
        i,r=divmod(j,k)
        if r<L:
            q[i]+=t*10**r
        elif r>=k-2:
            q[i+1]+=F(t,10**(k-r))
        else:
            raise ArithmeticError("nonzero edge in a constant block interior")
    if evaluate(q,z)!=difference(m):
        raise ArithmeticError("decimal reconstruction failed")
    return k,trim(q)


def exact_sqrt(x):
    if x<0:
        return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None


def polynomial_square(q):
    f=[8*x for x in q]
    f[0]+=1
    if (len(f)-1)%2:
        return None
    d=(len(f)-1)//2
    c=exact_sqrt(f[-1])
    if c is None:
        return None
    p=[F(0)]*(d+1)
    p[-1]=c
    for i in range(d-1,-1,-1):
        use=sum((p[j]*p[d+i-j] for j in range(i+1,d)),F(0))
        p[i]=(f[d+i]-use)/(2*c)
    for i,x in enumerate(f):
        got=sum((p[j]*p[i-j] for j in range(max(0,i-d),min(i,d)+1)),F(0))
        if got!=x:
            return None
    return p


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("coefficients",nargs="+",type=int,help="P in increasing powers")
    args=parser.parse_args()
    k,q=construct(args.coefficients)
    root=polynomial_square(q)
    print(json.dumps({"P":args.coefficients,"for_k_at_least":k,"D_coefficients":list(map(str,q)),
                      "odd_square_root":list(map(str,root)) if root is not None else None},indent=2))
