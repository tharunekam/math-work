from itertools import product
from math import gcd, prod
from hashlib import sha256
import json


def norm(z):
    x, y = z
    return ((2*x-y)**2 + 3*y*y)//4


def multiply(z, w):
    x, y = z
    u, v = w
    return x*u-y*v, y*u+(x-y)*v


def conjugate(z):
    return z[0]-z[1], -z[1]


def determinant(z, w):
    return z[0]*w[1]-z[1]*w[0]


def factors(n):
    out = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def split_squarefree(n):
    fs = factors(n)
    return n > 1 and len(set(fs)) == len(fs) and all(r % 3 == 1 for r in fs)


def determinant_review():
    z = [w for w in product(range(-12,13), repeat=2) if split_squarefree(norm(w))]
    count = 0
    for a,b in product(z, repeat=2):
        p,q = norm(a),norm(b)
        if gcd(p,q) != 1:
            continue
        d1,d2 = determinant(a,b),determinant(a,conjugate(b))
        assert 3*max(d1*d1,d2*d2) >= max(p,q)
        count += 1
    return count


def wrapped_witness(t):
    a,b=(24,1),(217,9)
    p,q=norm(a),norm(b)
    P=p*q
    primes=factors(P)
    tags=[(a,b),(a,conjugate(b))]
    def point(h,i,j):
        u,v=tags[h]
        x,y=multiply(u,v)
        return x+q*i*u[0]+p*j*v[0], y+q*i*u[1]+p*j*v[1]
    def closest_i(h,j):
        # Solve the quadratic in i using finite differences of its exact norm.
        f0=norm(point(h,0,j))
        fp=norm(point(h,1,j))
        fm=norm(point(h,-1,j))
        # f(i)=A i^2+B i+C; nearest integer to -B/(2A), ties toward +infinity.
        A=(fp+fm-2*f0)//2
        B=(fp-fm)//2
        assert A == p*q*q
        return (-B+A)//(2*A)
    def eligible(z):
        return norm(z)<P*P and all(norm(z)%r==0 and not(z[0]%r==0 and z[1]%r==0) for r in primes)
    near=[]
    for r in range(4*t+1):
        band=[]
        for h in range(-t,t+1):
            j=r+q*h
            i0=closest_i(0,j)
            for d in [0,1,-1,2,-2,3,-3,4,-4]:
                z=point(0,i0+d,j)
                if eligible(z):
                    band.append((i0+d,j,z))
                    break
        if len(band)==2*t+1:
            near.extend(band)
        if len(near)==(2*t+1)*t:
            break
    far=[]
    for j,d in product(range(-4*t,4*t+1), repeat=2):
        i=closest_i(1,j)+d
        z=point(1,i,j)
        if eligible(z):
            far.append((i,j,z))
    far=sorted(far,key=lambda v:norm(v[2]))[:len(near)]
    assert len(near)==len(far)==(2*t+1)*t
    a0=[v[2] for v in near];b0=[v[2] for v in far]
    A=a0+list(map(conjugate,a0));B=b0+list(map(conjugate,b0))
    assert len(set(A+B))==len(A+B)
    labels=set()
    for x,y in product(A,B):
        L=norm((x[0]-y[0],x[1]-y[1]))
        assert gcd(L,P) in (p,q)
        labels.add(L)
    assert gcd(*labels)==1
    expected={3:(627,8226845369008),5:(3799,21478770753979)}
    radius2=max(map(norm,A+B))
    assert (len(labels),radius2)==expected[t]
    return dict(t=t,n=len(A),palette=len(labels),radius2=radius2,edges=len(A)*len(B),palette_sha256=sha256(','.join(map(str,sorted(labels))).encode()).hexdigest())


if __name__=='__main__':
    print(json.dumps(dict(determinant_pairs=determinant_review(),wrapped=[wrapped_witness(t) for t in [3,5]]),indent=2))
