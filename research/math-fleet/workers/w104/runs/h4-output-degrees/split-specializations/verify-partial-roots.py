"""Check reported witnesses via Frobenius fixed-point gcds, without using DDF."""
from pathlib import Path
from math import gcd, lcm
import json,sys

def rem(a,b):
    while a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a
def pgcd(a,b):
    while b:a,b=b,rem(a,b)
    return a
def square(x):
    return int(bin(x)[2:].replace('0','a').replace('1','b').replace('a','00').replace('b','01'),2) if x else 0

def derivative(a):
    return (a & int('10'*((a.bit_length()+1)//2),2)) >> 1

def Dpoly(d):
    a=0;s=d
    while s:
        if s!=d:a|=1<<s
        s=(s-1)&d
    return a|1

def compose(h,D):
    acc=0
    for i in range(h.bit_length()-1,-1,-1):
        x=D;y=0
        while x:
            u=x&-x
            y^=acc<<(u.bit_length()-1);x-=u
        acc=y^((h>>i)&1)
    return acc

def degree_counts(P,wanted):
    assert pgcd(P,derivative(P))==1
    checks={i for k in wanted for i in range(1,k+1) if k%i==0}
    fixed={};exact={};x=2
    for k in range(1,max(checks)+1):
        x=rem(square(x),P)
        if k in checks:
            fixed[k]=pgcd(P,x^2).bit_length()-1
            exact[k]=fixed[k]-sum(v for i,v in exact.items() if k%i==0)
    assert all(v%i==0 and v>=0 for i,v in exact.items())
    return {k:exact[k]//k for k in wanted}

def check_h(h):
    e=h.bit_length()-1
    assert degree_counts(h,[e])=={e:1}
    return e
def verify(row):
    d=row['d'];D=Dpoly(d);assert D.bit_length()-1==d-1
    G=row['zero'];assert pow(2,G,d)==1
    for W in row['witnesses']:
        h=int(W['h'],16);e=check_h(h);expected={int(i):v for i,v in W['degrees'].items()}
        P=compose(h,D);assert sum(i*v for i,v in expected.items())==e*(d-1)
        assert degree_counts(P,expected)==expected
        L=lcm(*expected);G=gcd(G,L)
        assert W['lcm']==L and W['bound']==G
    assert row['bound']==G
    if 2%G==0:
        assert row['even_lower']==d-1
    elif row['partial']:
        W=row['partial'];h=int(W['h'],16);e=check_h(h);expected={int(i):v for i,v in W['selected'].items()}
        assert W['degree']==e and degree_counts(compose(h,D),expected)==expected
        L=lcm(*expected);assert L==W['extension'] and 2%gcd(L,G)==0
        assert all(i%e==0 for i in expected)
        assert sum((i//e)*v for i,v in expected.items())==W['lower']==row['even_lower']
    return (d,row['even_lower'],G)
if __name__=='__main__':
    rows=json.loads(Path(sys.argv[1]).read_text())
    out=[verify(r) for r in rows]
    print('Rows checked with independent Frobenius-gcd verifier:',len(out))
    print('Maximal in every sufficiently large even degree:',sum(k==d-1 for d,k,g in out))
    print('Lower bound at least six in every sufficiently large even degree:',sum(k>=6 for d,k,g in out))
    print('Remaining odd cores:',[(d,k,g) for d,k,g in out if k<6])
