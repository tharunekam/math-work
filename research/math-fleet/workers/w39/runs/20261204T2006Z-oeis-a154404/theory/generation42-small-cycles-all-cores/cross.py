from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, prod
from sympy import Poly, cyclotomic_poly, factorint, symbols


def mul(a,b):
    x,y=a
    z,w=b
    return x*z+y*w,x*w+y*z+y*w


def power(a,n):
    r=(1,0)
    while n:
        if n&1:
            r=mul(r,a)
        a=mul(a,a)
        n//=2
    return r


def primitive(d,q):
    c=[int(v) for v in Poly(cyclotomic_poly(q,x),x).all_coeffs()]
    a=power((0,1),2*d)
    r=(0,0)
    for z in c:
        u,w=mul(r,a)
        r=(u+z,w)
    u,w=mul(r,power((-1,1),d*(len(c)-1)))
    assert w==0 and u>0
    return u,len(c)-1


def fib_pair(n,p=None):
    if n==0:
        return 0,1
    a,b=fib_pair(n//2,p)
    c=a*(2*b-a)
    d=a*a+b*b
    r=(d,c+d) if n%2 else (c,d)
    return tuple(v%p for v in r) if p else r


x=symbols('x')
qs=(5,7,35,49,55,77,121,143,343,539,1001)
vals=[]
for q in qs:
    for d in (1,2,3,6,15,30):
        z,v=primitive(d,q)
        assert z*1000**(d*v)<2*1619**(d*v)
        vals.append((d,q,hex(z)))
print('all-core primitive rows',len(vals))
print('quotient digest',sha256(repr(sorted(vals)).encode()).hexdigest())

# Independent factor discovery; certify every returned factor with an ordinary sieve.
small={}
for q in (5,7,11,13,17,19,23,29,31,35,55):
    z,v=primitive(3,q)
    f={int(p):int(e) for p,e in factorint(z).items()}
    assert prod(p**e for p,e in f.items())==z
    assert len(f)==2 if q in (5,7) else 4*len(f)<=v
    small[q]=f
cores={}
for D in (6,12,18,24,30,36,48,60,72,84,96,120,144,180,240,360):
    d=D//2
    a,b=fib_pair(d)
    z=2*b-a if d%2 else a
    f={int(p):int(e) for p,e in factorint(z).items()}
    assert prod(p**e for p,e in f.items())==z
    cores[D]=f
maxp=max(p for f in list(small.values())+list(cores.values()) for p in f)
n=isqrt(maxp)
sieve=bytearray(b'\x01')*(n+1)
sieve[0:2]=b'\x00\x00'
for p in range(2,isqrt(n)+1):
    if sieve[p]:
        sieve[p*p:n+1:p]=b'\x00'*((n-p*p)//p+1)
ps=[p for p in range(2,n+1) if sieve[p]]
for f in list(small.values())+list(cores.values()):
    for p in f:
        assert p>=2 and all(p%r for r in ps if r*r<=p)
print('D=6 exact small quotient factorizations',len(small))
print('small counts',[(q,len(f)) for q,f in small.items()])
for q,V,den in ((37,36,3),(77,60,3),(65,48,6)):
    assert q*V*1000**12*V**8>den*1619**12*(V+1)**8
L=719
V=(L-1)**2
assert L*L*V*1000**48*V**8>24*1619**48*(V+1)**8
print('D=12 threshold',L,V,L*L*V//24)
rows=[]
for D,f in cores.items():
    U=[u for u in range(D) if gcd(u,D)==1]
    masses=[]
    for m in (6,2):
        hits=0
        for p in f:
            if p==2:
                continue
            hist=Counter(fib_pair(m*u,p)[0] for u in U)
            hits+=max((c for v,c in hist.items() if v),default=0)
        masses.append(Fraction(hits,len(U)))
    rows.append((D,*map(str,masses)))
print('core profiles (D, odd, even)',rows)
print('both parities eligible',[D for D,a,b in rows if Fraction(a)<3 and Fraction(b)<3])
print('even only eligible',[D for D,a,b in rows if Fraction(a)>=3 and Fraction(b)<3])
