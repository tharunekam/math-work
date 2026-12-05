"""Verify an integer Lucas/ECPP certificate tree using only standard Python."""
import json
from math import gcd
from pathlib import Path

def mr64(n):
    assert 2<=n<2**64
    if n%2==0:
        return n==2
    d=n-1
    e=0
    while d%2==0:
        d//=2
        e+=1
    for a in (2,325,9375,28178,450775,9780504,1795265022):
        if a%n==0:
            continue
        z=pow(a,d,n)
        if z in (1,n-1):
            continue
        for _ in range(1,e):
            z=z*z%n
            if z==n-1:
                break
        else:
            return False
    return True

def multiply(k,point,a,n):
    def add(P,Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x,y=P
        X,Y=Q
        if x==X and (y+Y)%n==0:
            return None
        if x==X:
            assert y==Y
            numerator,denominator=3*x*x+a,2*y
        else:
            numerator,denominator=Y-y,X-x
        assert gcd(denominator,n)==1
        m=numerator*pow(denominator,-1,n)%n
        x3=(m*m-x-X)%n
        return (x3,(m*(x-x3)-y)%n)
    result=None
    for bit in bin(k)[2:]:
        result=add(result,result)
        if bit=='1':
            result=add(result,point)
    return result

def verify(c):
    n=int(c['n'])
    if c['type']=='mr64':
        assert mr64(n)
    elif c['type']=='lucas':
        product=1
        primes=set()
        for data in c['cert']:
            q,e,a=int(data['q']),data['e'],int(data['a'])
            assert verify(data['sub'])==q and q not in primes and e>=1
            primes.add(q)
            product*=q**e
            assert (n-1)%q==0 and pow(a,n-1,n)==1
            assert gcd(pow(a,(n-1)//q,n)-1,n)==1
        assert product==n-1
    else:
        assert c['type']=='elliptic'
        q=verify(c['sub'])
        t,s,a=int(c['t']),int(c['s']),int(c['a'])
        x,y=map(int,c['P'])
        b=(y*y-x**3-a*x)%n
        assert n>=5 and gcd(n,6)==1 and gcd(n,4*a**3+27*b*b)==1
        assert t*t<4*n and s>0 and n+1-t==s*q
        assert (q-1)**2>n and ((q-1)**2+n)**2>4*(q+1)**2*n
        R=multiply(s,(x%n,y%n),a,n)
        assert R is not None and multiply(q,R,a,n) is None
    return n

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    certs=json.loads((here/'five-large-mixed-certificates.json').read_text())
    expected=json.loads((here/'five-prime-odd-search-summary.json').read_text())['large_factors_to_certify']
    assert sorted(map(verify,certs))==sorted(map(int,expected))
    print('All five large factors have complete Lucas or elliptic certificates with exact 64-bit terminals.')
