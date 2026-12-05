"""Certify all-order perfect-square cumulant bounds from Wästlund's recurrence."""
from fractions import Fraction as F
from math import gcd, lcm
from functools import reduce
from collections import Counter
import sys


def square_numerator(k):
    degree = k*(k-1)//2
    size = degree+3
    zero = [F(0)]*size
    one = [F(1), *zero[1:]]
    L = {(0,0): one}
    alphas = []
    for i in range(1,k+1):
        for j in range(i+1):
            R = L.get((i-1,j-1),zero).copy()
            if j<i:
                alpha = F(k*(i-j),(k-j)*i)
                alphas.append(alpha)
                R = [a+b/(k-j) for a,b in zip(R,L[i-1,j])]
            else:
                alpha = F(0)
            if j:
                weight = F(k*(i-j+1),i)
                for b in range(1,size):
                    R[b] += weight*L[i,j-1][b-1]
            for b in range(1,size):
                R[b] += alpha*R[b-1]
            L[i,j] = R
    P = L[k,k].copy()
    for alpha in alphas:
        for i in range(size-1,0,-1):
            P[i] -= alpha*P[i-1]
    assert P[0]==1 and P[degree]!=0 and P[degree+1:]==[0,0]
    return P[:degree+1],alphas


def primitive(poly):
    d = reduce(gcd, poly)
    return [v//d for v in poly]


def disk(P,R):
    """Rational Schur reduction, coefficient arrays in ascending degrees."""
    B = lcm(*(v.denominator for v in P))
    n = len(P)-1
    v = [int(B*p)*R.numerator**i*R.denominator**(n-i) for i,p in enumerate(P)]
    v = primitive(v)
    while len(v)>1:
        if abs(v[-1])>=abs(v[0]):
            return False
        v = primitive([v[0]*v[i]-v[-1]*v[-1-i] for i in range(len(v)-1)])
    return v[0]!=0


def basis(P, alpha):
    # Least common integral scale for all Newton coefficients and pole reciprocals.
    prime_power = Counter()
    for i,c in enumerate(P[1:],1):
        n=c.denominator
        p=2
        while p*p<=n:
            exponent=0
            while n%p==0:
                n//=p
                exponent+=1
            if exponent:
                prime_power[p]=max(prime_power[p],(exponent+i-1)//i)
            p += 1 if p==2 else 2
        if n>1:
            prime_power[n]=max(1,prime_power[n])
    b = 1
    for p,e in prime_power.items():
        b *= p**e
    return lcm(b,*(x.denominator for x in alpha))


def check(k):
    P, alpha = square_numerator(k)
    d = len(P)-1
    for den in (2,3,4,5,6,8,10,12,16,20,24,32,40,48,64,80,96,128,160,192,256,512,1024,2048,4096):
        R = 1+F(1,den)
        if disk(P,R):
            break
    else:
        raise ValueError(("no verified radius",k))
    unit = alpha.count(F(1))
    assert unit==2*k-1
    remaining=[a for a in alpha if a<1]
    rho=max(remaining,default=F(0))
    p=1
    while len(remaining)*rho**p+d/R**p>=1:
        p+=1
    B=basis(P,alpha)
    coeff=[c*B**i for i,c in enumerate(P)]
    assert all(v.denominator==1 for v in coeff)
    coeff=list(map(int,coeff))
    scaled=[a*B for a in alpha]
    assert all(s.denominator==1 for s in scaled)
    scaled=list(map(int,scaled))
    accum=[1]*len(alpha)
    powers=[d]
    scale=1
    low, high = None,None
    for j in range(1,p):
        scale*=B
        accum=[v*a for v,a in zip(accum,scaled)]
        v=-sum(coeff[i]*powers[j-i] for i in range(1,min(d,j-1)+1))
        if j<=d:
            v-=j*coeff[j]
        powers.append(v)
        h=sum(accum)-v
        assert k*scale<=h<=2*k*scale, (k,j,F(h,scale))
        value=F(h,scale)
        if low is None or value<low[1]:low=(j,value)
        if high is None or value>high[1]:high=(j,value)
    print(f"k={k} degree={d} radius={R} tail_from={p} unit_poles={unit} finite_orders={p-1} "
          f"smallest_order={low[0] if low else None} largest_order={high[0] if high else None} PASS",flush=True)


if __name__=="__main__":
    for k in map(int,sys.argv[1:]):
        check(k)
