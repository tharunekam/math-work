"""Independent binary Frobenius-gcd verification of all rational specializations."""
import json,sys
from pathlib import Path
from math import gcd,lcm
from functools import cache

def rem(x,y):
    while x.bit_length()>=y.bit_length():x^=y<<(x.bit_length()-y.bit_length())
    return x

def pgcd(x,y):
    while y:x,y=y,rem(x,y)
    return x

def mul(x,y):
    terms=0
    for j in range(y.bit_length()):
        if y>>j&1:terms^=x<<j
    return terms

def pwr(x,j):
    out=1
    for k in bin(j)[2:]:
        out=square(out)
        if k=='1':out=mul(out,x)
    return out

SQUARES=[sum(1<<(2*j) for j in range(8) if a>>j&1) for a in range(256)]
def square(x):
    return int.from_bytes(b''.join(SQUARES[i].to_bytes(2,'little') for i in x.to_bytes((x.bit_length()+7)//8,'little')),'little')

def deriv(x):
    return (x&int('10'*((x.bit_length()+1)//2),2))>>1

def irreducible(h):
    n=h.bit_length()-1
    x=2
    for i in range(1,n+1):
        x=rem(square(x),h)
        if i<=n//2 and pgcd(x^2,h)!=1:return False
    return x==2

@cache
def half(j):
    # The rational parameter z=X²+X is an alternative to Dickson recurrence.
    # Build M_j(X)=X^j+(X+1)^j in the z-basis by clearing its leading terms.
    M=pwr(3,j)^(1<<j)
    T=0
    while M:
        n=M.bit_length()-1
        assert n%2==0
        T^=1<<(n//2)
        M^=pwr(6,n//2)
    # t=1/z. H_j(t)=t^((j-1)/2) M_j(1/t).
    k=(j-1)//2
    return sum(1<<(k-i) for i in range(k+1) if T>>i&1)

@cache
def fibre(a,b,h):
    assert irreducible(h)
    N=pwr(half(a),b)<<((b-a)//2);D=pwr(half(b),a)
    k=a*(b-1)//2;e=h.bit_length()-1
    assert pgcd(N,D)==1 and N.bit_length()-1==D.bit_length()-1==k
    r=0
    for j in range(e+1):
        if h>>j&1:r^=mul(pwr(N,j),pwr(D,e-j))
    assert r.bit_length()-1==e*k and pgcd(r,deriv(r))==1
    return r

def exact_counts(poly,wanted):
    todo={j for d in wanted for j in range(1,d+1) if d%j==0}
    found={};x=2
    for j in range(1,max(todo)+1):
        x=rem(square(x),poly)
        if j in todo:
            total=pgcd(poly,x^2).bit_length()-1
            smaller=sum(i*c for i,c in found.items() if j%i==0)
            assert (total-smaller)%j==0
            found[j]=(total-smaller)//j
    return all(found[j]==c for j,c in wanted.items())

def check(rows):
    for r in rows:
        a,b=r['a'],r['b'];K=a*(b-1)//2;c=0
        assert r['degree']==K
        for w in r['full']:
            f=fibre(a,b,w['h']);ds={int(j):cnt for j,cnt in w['degrees'].items()}
            assert sum(j*cnt for j,cnt in ds.items())==f.bit_length()-1
            assert exact_counts(f,ds)
            c=gcd(c,lcm(*ds))
        w=r['selected'];ds={int(j):cnt for j,cnt in w['degrees'].items()}
        assert c==r['constant_bound'] and gcd(c,lcm(*ds))==1
        assert exact_counts(fibre(a,b,w['h']),ds)
        fixed=sum(j*cnt for j,cnt in ds.items())
        assert fixed==(w['h'].bit_length()-1)*r['count'] and r['count']>=3
    need={(a,b) for a in range(5,32,2) for b in range(a+2,32,2) if gcd(a*b,3)==1 and gcd(a,b)==1}
    assert {(r['a'],r['b']) for r in rows}==need and len(rows)==len(need)
    return dict(ratios=len(rows),min_certified_sheets=min(r['count'] for r in rows),max_degree=max(r['degree'] for r in rows))

if __name__=='__main__':print(json.dumps(check(json.loads(Path(sys.argv[1]).read_text())),sort_keys=True))
