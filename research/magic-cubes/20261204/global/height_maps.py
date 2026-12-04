"""Exact projective heights for a variable Fermat generator, with p-adic and real bounds."""
from fractions import Fraction as F
from functools import cache
from math import comb,gcd

import sympy as s

x=s.Symbol('x')

@cache
def multiple(n):
    d=x**3-1
    if n==1:
        return 12*(x*x+x+1),36*(x*x+x+1)*(x+1)
    if n<0:
        X,Y=multiple(-n)
        return X,-Y
    j=n//2
    X,Y=multiple(j)
    U,V=multiple(n-j)
    slope=s.cancel(3*X**2/(2*Y) if n%2==0 else (V-Y)/(U-X))
    xx=s.factor(slope**2-X-U)
    return xx,s.factor(slope*(X-xx)-Y)

@cache
def low(n):
    X,Y=multiple(n)
    return s.factor((Y-36*(x**3-1))/(6*X))

def primitive_forms(f):
    top,bottom=s.fraction(s.cancel(f))
    a,b=s.Poly(top,x,domain=s.ZZ),s.Poly(bottom,x,domain=s.ZZ)
    content=gcd(int(a.content()),int(b.content()))
    d=max(a.degree(),b.degree())
    return tuple([int(P.nth(j))//content for j in range(d+1)] for P in (a,b))

def values(poly,v):
    result=0
    for c in reversed(poly):
        result=result*v+c
    return result

def modvals(poly,v,m):
    result=0
    for c in reversed(poly):
        result=(result*v+c)%m
    return result

def p_bound(A,B,p,restricted=False):
    residues=[0]
    modulus=1
    exponent=0
    while residues:
        modulus*=p
        nxt=[]
        for a in residues:
            for j in range(p):
                z=a+(modulus//p)*j
                if restricted and z%p:continue
                if modvals(A,z,modulus)==0 and modvals(B,z,modulus)==0:
                    nxt.append(z)
        if not nxt:break
        exponent+=1
        residues=nxt
    return exponent


def bernstein(poly,left,right):
    d=len(poly)-1
    power=[sum(poly[j]*comb(j,i)*left**(j-i)*(right-left)**i
               for j in range(i,d+1)) for i in range(d+1)]
    return [sum(power[i]*F(comb(j,i),comb(d,i)) for i in range(j+1))
            for j in range(d+1)]

def spread(poly):
    if min(poly)>0:return min(poly)
    if max(poly)<0:return -max(poly)
    return F(0)

def real_bound(A,B,depth=0):
    if depth==0:
        return min(real_bound(A,B,1),real_bound(A[::-1],B[::-1],1))
    block=[]
    for j in range(-16,16):
        left,right=F(j,16),F(j+1,16)
        lower=max(spread(bernstein(A,left,right)),spread(bernstein(B,left,right)))
        if not lower:raise AssertionError((left,right))
        block.append(lower)
    return min(block)

def data(k,n):
    r=primitive_forms(-low(-k)/low(k))
    A,B=primitive_forms(low(n)/low(k))
    P,Q=(s.Poly.from_list(list(reversed(f)),gens=x) for f in (A,B))
    # A finite common factor at a prime is detected in one of the two charts.
    # Include common leading coefficients separately for the point at infinity.
    resultant=int(s.resultant(P,Q,x))
    possible=set(s.factorint(abs(resultant)))
    possible.update(s.factorint(gcd(abs(A[-1]),abs(B[-1]))))
    gcd_bound=1
    for p in sorted(possible):
        if p<=1:continue
        exponent=max(p_bound(A,B,p),p_bound(A[::-1],B[::-1],p,True))
        gcd_bound*=p**exponent
    upper=max(sum(map(abs,P)) for P in r)
    lower=real_bound(A,B)
    degree_gap=len(A)-len(r[0])
    H=s.integer_nthroot(int(upper*gcd_bound/lower),degree_gap)[0]
    print(k,n,'degrees',len(A)-1,len(r[0])-1,'primes',sorted(possible),
          'gcd',gcd_bound,'real',str(lower),'pivot_upper',upper,'height_cap',H,flush=True)
    return int(H),r,(A,B)


def evaluate(polys,a,b):
    num,den=polys
    d=len(num)-1
    A=sum(v*a**j*b**(d-j) for j,v in enumerate(num))
    B=sum(v*a**j*b**(d-j) for j,v in enumerate(den))
    if not B:return None
    return F(A,B)


def all_neighbors(k,nondivisors):
    Hmax=max(data(k,n)[0] for n in nondivisors)
    R=primitive_forms(-low(-k)/low(k))
    maximum=int(s.integer_nthroot(2*k*k+4,2)[0])
    maps={j:primitive_forms(low(j)/low(k)) for j in range(-maximum,maximum+1)
          if j and abs(j)!=k}
    count=0;one=0;many=0
    for b in range(1,Hmax+1):
        for a in range(-Hmax,Hmax+1):
            if a in (0,b,-b) or gcd(a,b)!=1:continue
            r=evaluate(R,a,b)
            if r is None or r<=1:continue
            count+=1
            good=[]
            for j,M in maps.items():
                v=evaluate(M,a,b)
                if v is None or v<=1 or max(v.numerator,v.denominator)>r.numerator:
                    continue
                # Verify the actual completion cube and positivity rather than inferring them from the map.
                value=v**3+r**3-1
                rn,ok=s.integer_nthroot(value.numerator,3)
                rd,ok2=s.integer_nthroot(value.denominator,3)
                assert ok and ok2 and rn>0
                good.append((j,v))
            if len(good)>1:
                many+=1;print('eligible pivot',k,F(a,b),r,good,flush=True)
            if len(good)==1:one+=1
    print('k=',k,'height_cap=',Hmax,'possible_positive_pivots=',count,
          'with_one_neighbor=',one,'with_two_or_more=',many,flush=True)

if __name__=='__main__':
    all_neighbors(3,[2,-2,4,-4])
