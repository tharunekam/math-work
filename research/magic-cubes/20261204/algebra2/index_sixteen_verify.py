"""Independent verification of the signed index-16 seed and its two saturated planes."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from math import isqrt
from itertools import product
from sympy import integer_nthroot,isprime,primerange

root=Path(__file__).resolve().parent.parent
O=(0,1,0)


def jdouble(P,p):
    X,Y,Z=P
    if not Y or not Z:return O
    a=X*X%p;b=Y*Y%p;c=b*b%p
    d=2*((X+b)**2-a-c)%p
    e=3*a%p
    U=(e*e-2*d)%p
    return U,(e*(d-U)-8*c)%p,(2*Y*Z)%p


def jadd(P,Q,p):
    X,Y,Z=P;V,W,T=Q
    if not Z:return Q
    if not T:return P
    u=X*T*T%p;v=V*Z*Z%p
    a=Y*pow(T,3,p)%p;b=W*pow(Z,3,p)%p
    h=(v-u)%p;r=(b-a)%p
    if not h:return O if r else jdouble(P,p)
    h2=h*h%p;h3=h*h2%p
    x=(r*r-h3-2*u*h2)%p
    return x,(r*(u*h2-x)-a*h3)%p,h*Z*T%p


def jmul(n,P,p):
    Q=O
    for digit in bin(n)[2:]:
        Q=jdouble(Q,p)
        if digit=='1':Q=jadd(Q,P,p)
    return Q


def jeq(P,Q,p):
    X,Y,Z=P;U,V,T=Q
    if not Z or not T:return Z==T==0
    return (X*T*T-U*Z*Z)%p==0 and (Y*T**3-V*Z**3)%p==0


def red(v,p):
    return (v.numerator%p)*pow(v.denominator%p,-1,p)%p


def rank_one_and_seed():
    # Compute 1G,4G,16G on short Weierstrass form, then invert to the Fermat model.
    D=10001**3-10000**3
    G=(F(12*D),F(36*D*20001))
    pts=[G]
    for _ in range(4):pts.append(qadd(pts[-1],pts[-1]))
    rows=[]
    for k in (4,0,2):
        X,Y=pts[k]
        lo=(Y-36*D)/(6*X);hi=(Y+36*D)/(6*X)
        assert 0<lo<hi and hi**3-lo**3==D
        rows.append((lo,hi))
    g=[(lo/rows[0][0],hi/rows[0][0]) for lo,hi in rows]
    one,r=g[0]
    assert one==1 and len({v for row in g for v in row})==6
    assert all(hi**3-lo**3==r**3-1 for lo,hi in g)
    assert 1<g[2][0]<g[1][0] and all(H(g[i][0])<H(r) for i in (1,2))
    w=F(10001**3+10000**3,D)
    assert F(7,6)**(3*14**2)>46*H(w)**3
    for ell,p in zip((2,3,5,7,11,13),(11,5,29,41,131,233)):
        assert isprime(p) and p%3==2 and D%p and (p+1)%ell==0
        A=tuple(red(v,p) for v in G)+(1,)
        assert jmul((p+1)//ell,A,p)[2] and not jmul(p+1,A,p)[2]
    print("index-16 six-root positive control; exact axis height bit lengths",[H(r).bit_length()]+[H(g[i][0]).bit_length() for i in (1,2)],"primitive index cap 13; all six individual divisor tests passed.")
    return g


def qadd(P,Q):
    if P is None:return Q
    if Q is None:return P
    a,b=P;c,d=Q
    if a==c and b==-d:return None
    lam=(3*a*a/(2*b)) if P==Q else (b-d)/(a-c)
    x=lam*lam-a-c
    return x,lam*(a-x)-b


def H(v):return max(abs(v.numerator),v.denominator)

def cube(v):
    return integer_nthroot(v.numerator,3)[1] and integer_nthroot(v.denominator,3)[1]


def ordinate(P,D):
    X,Y=P
    # Subtract the cubes before dividing; factor Y to reduce integer operations.
    return Y*(3*(36*D)**2+Y*Y)/(108*X**3*D)


def twist(a,b,D):return 12*D/(a+b),36*D*(a-b)/(a+b)


def axis(g,i,expected=None):
    s,u=g[i];r=g[0][1];other=g[3-i][0]
    D=s**3-1;assert not cube(D) and not cube(D/2)
    P=twist(s,-F(1),D);Q=twist(u,-r,D)
    for point in (P,Q):
        X,Y=point;assert Y*Y==X**3-432*D**2
    heights=[H(ordinate(v,D)).bit_length() for v in (P,Q,qadd(P,Q))]
    a,b,c=heights
    lo,hi=F(c-a-b-8,2),F(c-a-b+10,2)
    lower=min(a,b)-4-max(abs(lo),abs(hi))
    upper=3*(H(s).bit_length()+H(r).bit_length())+3
    cap=isqrt(100*(a+2)*(b+2)//243)
    if expected is None:
        expected=(9869,9868,F(17,2),F(35,2),F(19701,2),19779,6334) if i==1 else (9284,9283,F(5,2),F(23,2),F(18543,2),19194,5959)
    assert (a-4,b-4,lo,hi,lower,upper,cap)==expected
    assert int(upper/lower)==2
    nweak=0;hits=[]
    for m,n in product((-1,0,1),repeat=2):
        if m==n==0:continue
        A=qadd((P[0],m*P[1]) if m else None,(Q[0],n*Q[1]) if n else None)
        assert A and A[0]
        x=(A[1]-36*D)/(6*A[0])
        if x>1 and x!=r and H(x)<=H(r):
            nweak+=1
            if cube(x**3+other**3-1):hits.append((m,n))
    assert not hits
    print("axis",i,"ordinate height bit lengths",heights,"dot bounds",lo,hi,"lambda_min",lower,"cap(q)",upper,"index cap",cap,"8 signed nonzero pairs;",nweak,"pass axis/height constraints, 0 completions.",flush=True)
    return D,P,Q,cap


def rows(i,D,P,Q,cap,filename=None):
    @cache
    def field(p):
        assert isprime(p) and p>=5 and p%3==2
        d=red(D,p);assert d
        points=[tuple(red(v,p) for v in S)+(1,) for S in (P,Q)]
        for x,y,z in points:assert (y*y-x**3+432*d*d)%p==0
        return points
    path=root/'global2'/(filename or f'missing_saturation_axis{i}.tsv')
    lines=path.read_text().splitlines()
    assert lines[0]=="ell p1 a1 b1 p2 a2 b2"
    primes=list(primerange(2,cap+1))
    assert len(lines)-1==len(primes)
    for ell,line in zip(primes,lines[1:]):
        l,p,a,b,q,c,d=map(int,line.split())
        assert l==ell and p!=q and (a*d-b*c)%ell
        for prime,aa,bb in ((p,a,b),(q,c,d)):
            assert (prime+1)%ell==0 and aa in (0,1) and 0<=bb<ell
            u,v=[jmul((prime+1)//ell,T,prime) for T in field(prime)]
            assert u[2] or v[2]
            assert jmul(ell,u,prime)[2]==jmul(ell,v,prime)[2]==0
            assert jeq(jmul(bb,u,prime),jmul(aa,v,prime),prime)
    print("axis",i,"all",len(primes),"primes, from",primes[0],"to",primes[-1],"; two order and directional tests at good primes per row;",field.cache_info().currsize,"distinct reduction primes.",flush=True)


if __name__=='__main__':
    g=rank_one_and_seed()
    for i in (1,2):
        rows(i,*axis(g,i))
