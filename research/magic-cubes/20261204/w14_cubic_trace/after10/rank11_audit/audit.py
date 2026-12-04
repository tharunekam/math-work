"""Independent Kummer height enclosure and verification of every reduction certificate."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
import json
from sympy import Matrix,factorint,primerange,isprime

here=Path(__file__).resolve().parent
base=here.parents[2]
refs=base/'w14_constructive/rank11'
data=json.loads((base/'root/elkies_rogers_rank11.json').read_text())
d=int(data['d']);minimal=[tuple(map(Q,r)) for r in data['points']]
factors=factorint(d)
assert 2 not in factors and 3 in factors and set(factors.values())=={1}
assert all(y*y+y==x**3+(d*d-1)//4 for x,y in minimal)
curves=[(4*x,8*y+4) for x,y in minimal];tors=(Q(0),Q(4*d))
log2lo=Q(693147,10**6);log2hi=Q(693148,10**6)
logpart=2*sum(Q(1,3)**(2*j+1)/(2*j+1) for j in range(10))
logrem=2*Q(1,3)**21/(21*(1-Q(1,9)))
assert log2lo<logpart<logpart+logrem<log2hi

def floor_log2(a,b):
    n=a.bit_length()-b.bit_length()
    if n>=0:return n if a>=b*2**n else n-1
    return n if a*2**(-n)>=b else n-1

def height(x):
    a,b=x.numerator,x.denominator;g=gcd(a,d)
    for _ in range(4):
        A=a**4-2*d*d*a*b**3;B=4*a**3*b+d*d*b**4
        gg=gcd(A,B);assert gg==g*g
        a,b=A//gg,B//gg
        if b<0:a,b=-a,-b
        assert gcd(a,d)==g
    v=max(abs(a)**3,d*d*b**3)
    l=floor_log2(v,32*g*g);u=floor_log2(5*v,g*g)+1
    assert l>0
    return Q(l,768)*log2lo,Q(u,768)*log2hi

def bound_group():
    n=len(minimal);v=[height(P[0]) for P in minimal]
    H=Matrix.zeros(n);W=Matrix.zeros(n)
    for i in range(n):
        for j in range(i+1):
            if i==j:l,h=v[i]
            else:
                x,y=minimal[i];u,z=minimal[j]
                xx=((y-z)/(x-u))**2-x-u
                a,b=height(xx);l=(a-v[i][1]-v[j][1])/2;h=(b-v[i][0]-v[j][0])/2
            H[i,j]=H[j,i]=(l+h)/2;W[i,j]=W[j,i]=(h-l)/2
    # For an unknown symmetric error E with |E_ij| <= W_ij,
    # diag(row sums of W)-E is positive semidefinite by diagonal dominance.
    R=H+Matrix.diag(*(sum(W.row(i)) for i in range(n)))
    assert all(R[:i,:i].det()>0 for i in range(1,n+1))
    det=R.det();upper=1+isqrt(int(det.p)//int(det.q))
    lower=Q(2,9)*floor_log2(d,1)*log2lo-Q(5,3)*log2hi
    assert lower>11
    # Use the same deliberately weak pi>3 and height>11 as the proof under review.
    idx2=(Q(upper*10395,64*3**5)**2)*Q(4,11)**11
    cap=isqrt(idx2.numerator//idx2.denominator)
    assert upper<=811722 and cap<=2080
    print("four doublings, independent Gram, largest half-width",max(W))
    print("rational lower bound on every nonzero norm",lower,"covolume upper",upper,"full index upper",cap)

def add(P,Q,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u:
        if (y+v)%p==0:return None
        m=3*x*x*pow(2*y%p,-1,p)%p
    else:m=(y-v)*pow((x-u)%p,-1,p)%p
    z=(m*m-x-u)%p;return z,(m*(x-z)-y)%p

def mul(k,P,p):
    v=None
    while k:
        if k%2:v=add(v,P,p)
        k//=2;P=add(P,P,p)
    return v

def red(P,p):
    x,y=P
    if x.denominator%p==0:
        assert y.denominator%p==0;return None
    r=tuple(z.numerator*pow(z.denominator%p,-1,p)%p for z in P)
    assert (r[1]**2-r[0]**3-16*d**2)%p==0
    return r

def rank(A,p):
    B=[list(r) for r in A];n=len(B[0]);k=0
    for j in range(n):
        pivot=next((i for i in range(k,len(B)) if B[i][j]%p),None)
        if pivot is None:continue
        B[k],B[pivot]=B[pivot],B[k]
        inv=pow(B[k][j]%p,-1,p)
        for i in range(k+1,len(B)):
            a=B[i][j]*inv%p
            B[i]=[(x-a*y)%p for x,y in zip(B[i],B[k])]
        k+=1
    return k

def projections():
    by=defaultdict(list);n=0;maxp=0
    for line in (refs/'prime_saturation.rows').read_text().splitlines():
        e,p,*r=map(int,line.split());q,v=divmod(p+1,e)
        assert len(r)==11 and all(0<=z<e for z in r) and isprime(p) and p%3==2 and not v and q%e and d%p and p>3
        images=[mul(q,red(P,p),p) for P in curves]
        j=next(i for i,P in enumerate(images) if P is not None);gen=images[j]
        assert r[j]==1 and mul(e,gen,p) is None
        assert [mul(z,gen,p) for z in r]==images
        by[e].append(r);n+=1;maxp=max(p,maxp)
    assert sorted(by)==[int(v) for v in primerange(2,2081) if v!=3] and all(rank(A,e)==11 for e,A in by.items())
    print("verified",n,"entire finite projection rows at",len(by),"non-three indices; largest auxiliary prime",maxp)
    def vp(x,p):
        def ord_i(a):
            a=abs(a);v=0
            if not a:raise ValueError("zero")
            while a%p==0:v+=1;a//=p
            return v
        return ord_i(x.numerator)-ord_i(x.denominator)
    pts=curves+[tors]
    D=[[vp(y+4*d,l)%3 for x,y in pts] for l in factors]
    r0=rank(D,3);chosen=[]
    for p in primerange(5,10000):
        if p%3!=2 or (p+1)%9==0 or not d%p:continue
        ims=[mul((p+1)//3,red(T,p),p) for T in pts]
        gen=next((z for z in ims if z is not None),None)
        if gen is None:continue
        tab=[None,gen,add(gen,gen,p)]
        row=[tab.index(z) for z in ims]
        if rank(D+[row],3)>rank(D,3):D.append(row);chosen.append(int(p))
        if rank(D,3)==12:break
    assert rank(D,3)==12
    print("3-saturation character rank",r0,"from bad-prime valuations; full 12 including T via good primes",chosen)

if __name__=='__main__':bound_group();projections()
