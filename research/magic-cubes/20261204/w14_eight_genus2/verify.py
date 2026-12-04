"""Verify the saved finite reductions without PARI or its Cantor composer."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path
import json
import numpy as np
from sympy import isprime

here = Path(__file__).resolve().parent


@lru_cache(None)
def characters(p):
    table = np.full(p,-1,dtype=np.int64)
    table[0] = 0
    table[np.arange(1,p)**2 % p] = 1
    return table


def jacobian_order(p, a, b):
    """Use #Sym^2(C)(F_p) = #J(F_p) + p for a genus-two C."""
    assert isprime(p) and p>5 and a*b*(a-b)%p
    assert p<1000  # Bound all int64 products in the vectorized point count.
    A, B = a*a%p,(4*b-2*a)%p
    c = characters(p)
    x = np.arange(p,dtype=np.int64)
    u = x**3 % p
    n1 = p+2+int(c[(u*u+B*u+A)%p].sum())
    d = int(np.flatnonzero(c==-1)[0])
    # For x+i*y, i^2=d, Frobenius sends i to -i.
    y = x[:,None]
    u = (x**3+3*x*y*y*d)%p
    v = (3*x*x*y+y**3*d)%p
    s = (u*u+d*v*v+B*u+A)%p
    t = ((2*u+B)*v)%p
    n2 = p*p+2+int(c[(s*s-d*t*t)%p].sum())
    assert (n1*n1+n2)%2 == 0
    return (n1*n1+n2)//2-p


class Polynomials:
    """Coefficient tuples have increasing degree. Zero is the empty tuple."""
    def __init__(self,p):
        self.p=p

    def poly(self,seq):
        c=[x%self.p for x in seq]
        while c and c[-1]==0:
            c.pop()
        return tuple(c)

    def plus(self,u,v):
        c=[0]*max(len(u),len(v))
        for a in (u,v):
            for i,x in enumerate(a):
                c[i]+=x
        return self.poly(c)

    def scale(self,u,k):
        return self.poly(k*x for x in u)

    def prod(self,u,v):
        c=[0]*(len(u)+len(v))
        for i,x in enumerate(u):
            for j,y in enumerate(v):
                c[i+j]+=x*y
        return self.poly(c)

    def qr(self,a,b):
        assert b
        a=list(a)
        q=[0]*max(0,len(a)-len(b)+1)
        inv=pow(b[-1],-1,self.p)
        while len(a)>=len(b):
            offset=len(a)-len(b)
            coef=q[offset]=a[-1]*inv%self.p
            for j,y in enumerate(b):
                a[offset+j]=(a[offset+j]-coef*y)%self.p
            while a and a[-1]==0:
                a.pop()
        return self.poly(q),tuple(a)

    def quotient(self,a,b):
        q,r=self.qr(a,b)
        assert not r
        return q

    def rem(self,a,b):
        return self.qr(a,b)[1]

    def monic(self,a):
        return self.scale(a,pow(a[-1],-1,self.p)) if a else ()

    def gcd(self,a,b):
        while b:
            a,b=b,self.rem(a,b)
        return self.monic(a)

    def solve(self,rows,n):
        """A consistent possibly overdetermined system with unique solution."""
        p=self.p
        for i in range(n):
            k=next(k for k in range(i,len(rows)) if rows[k][i]%p)
            rows[i],rows[k]=rows[k],rows[i]
            inv=pow(rows[i][i],-1,p)
            rows[i]=[a*inv%p for a in rows[i]]
            for k,row in enumerate(rows):
                if k!=i and row[i]:
                    rows[k]=[(a-row[i]*b)%p for a,b in zip(row,rows[i])]
        assert all(not any(row) for row in rows[n:])
        return self.poly(rows[i][-1] for i in range(n))

    def add(self,D,E,h):
        u,v=D
        U,V=E
        if len(u)==1:
            return E
        if len(U)==1:
            return D
        sv=self.plus(v,V)
        d=self.gcd(self.gcd(u,U),sv)
        m=self.quotient(self.prod(u,U),self.prod(d,d))
        if len(m)==1:
            return ((1,),())
        # Generators of I(D)*I(E)/d. Solve for the graph y=v0(x) mod m
        # directly, rather than composing using a Bezout identity.
        generators=((self.scale(self.prod(u,V),-1),u),
                    (self.scale(self.prod(U,v),-1),U),
                    (self.plus(h,self.prod(v,V)),self.scale(sv,-1)))
        n=len(m)-1
        rows=[]
        for c,a in generators:
            c=self.rem(self.quotient(c,d),m)
            a=self.quotient(a,d)
            cols=[self.rem((0,)*k+a,m) for k in range(n)]
            for j in range(n):
                rows.append([(v0[j] if j<len(v0) else 0) for v0 in cols]+[(-c[j] if j<len(c) else 0)%self.p])
        v0=self.solve(rows,n)
        while len(m)>3:
            m=self.monic(self.quotient(self.plus(h,self.scale(self.prod(v0,v0),-1)),m))
            v0=self.rem(self.scale(v0,-1),m)
        assert self.rem(self.plus(h,self.scale(self.prod(v0,v0),-1)),m)==()
        return m,v0

    def times(self,D,n,h):
        ret=((1,),())
        for digit in bin(n)[2:]:
            ret=self.add(ret,ret,h)
            if digit=='1':
                ret=self.add(ret,D,h)
        return ret


def ratio(p, a, b, z, w, n, alpha, ell):
    R=Polynomials(p)
    # h(X) = X^6 f(alpha+1/X) via reversed Taylor coefficients.
    coeff=[a*a,0,0,4*b-2*a,0,0,1]
    h=R.poly(sum(comb(i,j)*c*alpha**(i-j) for i,c in enumerate(coeff) if i>=j) for j in reversed(range(7)))
    assert len(h)==6
    identity=((1,),())
    base=((0,1),(p-1,))
    pts=[]
    for u,v in zip(z,w):
        def red(q):
            return q.numerator*pow(q.denominator,-1,p)%p
        X=pow(red(u)-alpha,-1,p)
        Y=red(v)*X**3%p
        assert Y*Y%p==sum(c*X**i for i,c in enumerate(h))%p
        D=R.add((R.poly([-X,1]),R.poly([Y])),base,h)
        T=R.times(D,n//ell,h)
        assert R.times(T,ell,h)==identity
        pts.append(T)
    if pts[0]==identity:
        assert pts[1]!=identity
        return [0,1]
    T=identity
    for j in range(ell):
        if T==pts[1]:
            return [1,j]
        T=R.add(T,pts[0],h)
    raise ValueError('non-collinear residues')


def main():
    data=json.loads((here/'strips.json').read_text())
    primary={}
    for row in data:
        primary.setdefault(tuple(row['offsets']),row)
    target={(r['seed'],r['transpose'],k):r['rows'] for r in primary.values() if not r['old'] for k in (1,2,3)}
    lines=[literal_eval(l) for l in (here/'rank_certificates.log').read_text().splitlines()]
    assert len(target)==len(lines)==390
    primes=[]
    for seed,transpose,k,ell,q,r,s in lines:
        i,j,t=((0,1,2),(0,2,1),(1,2,0))[k-1]
        rows=target.pop((seed,transpose,k))
        a=rows[0][j]**3-rows[0][i]**3
        b=rows[0][t]**3-rows[0][i]**3
        z=[Fraction(rr[i]*rr[j],rr[t]) for rr in rows]
        w=[2*rr[i]**3+a-x**3 for rr,x in zip(rows,z)]
        assert all(y*y==x**6+(4*b-2*a)*x**3+a*a for x,y in zip(z,w))
        assert ell==5 and q[0]!=ell and q[1]%ell
        assert jacobian_order(q[0],a,b)==q[1]
        for p,n,alpha,vec in (r,s):
            assert n%ell==0 and n%(ell*ell)!=0
            assert n==jacobian_order(p,a,b)
            assert vec==ratio(p,a,b,z,w,n,alpha,ell)
        assert (r[3][0]*s[3][1]-s[3][0]*r[3][1])%ell
        primes.extend([q[0],r[0],s[0]])
    assert not target
    print('new genus-two quotients',len(lines),'Jacobian orders from point counts',len(primes),'pairs of divisor reductions',len(lines)*2,'distinct primes',len(set(primes)),'largest prime',max(primes))
    print('atlas quotient occurrences',len(data)*3,'inherited from old seeds',sum(row['old'] for row in data)*3,'new occurrences',(len(data)-sum(row['old'] for row in data))*3)


if __name__=='__main__':
    main()
