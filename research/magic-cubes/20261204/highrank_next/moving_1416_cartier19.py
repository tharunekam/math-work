"""Construct the p=19 curve and Cartier operator directly using polynomial Euclidean arithmetic."""
from hashlib import sha256
import numpy as np


p=19
one=np.array([1],dtype=np.int64)
zero=np.array([0],dtype=np.int64)


def trim(a):
    a=np.asarray(a,dtype=np.int64)%p
    idx=np.flatnonzero(a)
    return a[:idx[-1]+1] if len(idx) else zero.copy()


def plus(a,b):
    c=np.zeros(max(len(a),len(b)),dtype=np.int64)
    c[:len(a)]+=a;c[:len(b)]+=b
    return trim(c)


def times(a,b):
    return trim(np.convolve(a,b))


def power(a,k):
    r=one
    while k:
        if k%2:r=times(r,a)
        k//=2
        if k:a=times(a,a)
    return r


def division(a,b):
    a=trim(a).copy();b=trim(b)
    assert np.any(b)
    q=np.zeros(max(1,len(a)-len(b)+1),dtype=np.int64)
    inv=pow(int(b[-1]),-1,p)
    for i in range(len(a)-len(b),-1,-1):
        c=int(a[i+len(b)-1]) * inv%p
        q[i]=c
        a[i:i+len(b)]=(a[i:i+len(b)]-c*b)%p
    return trim(q),trim(a)


def exact(a,b):
    q,r=division(a,b);assert not np.any(r);return q


def gcd(a,b):
    while np.any(b):
        _,r=division(a,b);a,b=b,r
    return trim(a*pow(int(a[-1]),-1,p))


def normalize(curve):
    g=gcd(gcd(curve[0],curve[1]),curve[2])
    return tuple(exact(a,g) for a in curve)


def double(curve):
    u,l,w=curve
    u3,l3=power(u,3),power(l,3)
    return normalize((times(l,plus(2*u3,-l3)),times(u,plus(2*l3,-u3)),times(w,plus(u3,l3))))


def squarefree_twist():
    P=(np.array([0,1],dtype=np.int64),one,one)
    u4,l4,w4=double(double(P));u16,l16,w16=double(double((u4,l4,w4)))
    a=times(plus(power(l16,3),-power(w16,3)),power(w4,3))
    c=plus(times(power(l16,3),power(w4,3)),-times(power(l4,3),power(w16,3)))
    g=gcd(a,c);a=exact(a,g);c=exact(c,g);b=plus(c,-a)
    assert len(gcd(a,c))==1 and len(gcd(a,b))==1
    f=times(times(a,b),c)
    lead=int(f[-1]);f=trim(f*pow(lead,-1,p))
    der=lambda h: trim(np.arange(1,len(h),dtype=np.int64)*h[1:])
    g=gcd(f,der(f));w=exact(f,g);rad=np.array([lead],dtype=np.int64);e=0
    while len(w)>1:
        e+=1
        y=gcd(w,g);factor=exact(w,y)
        if e%3:rad=times(rad,power(factor,e%3))
        w=y;g=exact(g,y)
    assert len(g)==1 and len(rad)==1351 and len(gcd(rad,der(rad)))==1
    assert not np.any(rad[1::3]) and not np.any(rad[2::3])
    return rad


def rank(A):
    M=A.copy()%p;n=len(M);i=0
    for j in range(n):
        nonzero=np.flatnonzero(M[i:,j])
        if not len(nonzero):continue
        k=int(nonzero[0])+i
        M[[i,k]]=M[[k,i]]
        M[i,j:]=M[i,j:]*pow(int(M[i,j]),-1,p)%p
        M[i+1:,j:]=(M[i+1:,j:]-M[i+1:,j,None]*M[i,j:])%p
        i+=1
    return i


def main():
    f=squarefree_twist()
    # Origin plus all short-Weierstrass affine points over the prime field.
    nE=1+sum((y*y-x**3-16)%p==0 for x in range(p) for y in range(p))
    a=p+1-nE;assert a==-7
    compressed=f[::3]
    g=(len(f)-1)-2
    print('p',p,'E0 count',nE,'a_p',a,'squarefree degree',len(f)-1,'genus',g)
    print('compressed finite polynomial unsigned-byte sha256',sha256(np.uint8(compressed).tobytes()).hexdigest())
    dims=[[],[]];tr=0
    for k in [1,2]:
        # p≡1 mod 3, so Cartier sends each k-eigenspace to itself.
        fk=power(compressed,k*(p-1)//3)
        for e in range(3):
            ix=np.arange(e,450*k-1,3,dtype=np.int64)
            exp=p*(ix[:,None]+1)-1-ix[None,:]
            assert not np.any(exp%3)
            exp//=3
            valid=(exp>=0)&(exp<len(fk))
            W=np.zeros(exp.shape,dtype=np.int64);W[valid]=fk[exp[valid]]
            A=(W-a*np.eye(len(ix),dtype=np.int64))%p
            d1=len(ix)-rank(A);d2=len(ix)-rank((A@A)%p)
            assert d1==d2
            dims[k-1].append(d1)
            tr+=int(np.trace(W))
            print('k, j mod 3, dimension, nullities of shifted operator and square',k,e,len(ix),d1,d2)
    # Include the points over parameter infinity, since deg f is divisible by three.
    def evalp(poly,x):
        y=0
        for c in reversed(poly):y=(y*x+int(c))%p
        return y
    values=[evalp(f,x) for x in range(p)]+[int(f[-1])]
    nH=sum((z**3-v)%p==0 for v in values for z in range(p))
    assert tr%p==(p+1-nH)%p
    assert dims==[[0,0,0],[0,0,3]]
    print('H finite-field point count including infinity',nH,'Cartier trace mod 19',tr%p)
    print('algebraic multiplicity',sum(map(sum,dims)))


if __name__=='__main__':main()
