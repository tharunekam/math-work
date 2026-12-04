"""Necessary prime exponents of the common cubic difference on the translated strip."""
from fractions import Fraction as F
from pathlib import Path
from sympy import factorint,sqrt_mod,primitive_root
from weighted_completion_verify import rc,add,mul
here=Path(__file__).resolve().parent
ls=(here/'weighted_rank4_model.tsv').read_text().splitlines();d=int(ls[0]);p0,p1,p2,*K=[tuple(map(F,l.split())) for l in ls[1:]]
q1,q2=K[:2]
def factors(q):
    return set(factorint(abs(q.numerator)*q.denominator))
def ordp(a,p):
    if a==0:return 10**6
    m,n=a.numerator,a.denominator;v=0
    while m%p==0:v+=1;m//=p
    while n%p==0:v-=1;n//=p
    return v
def redf(a,p):return a.numerator*pow(a.denominator,-1,p)%p
def pt(P,p):return None if P is None or P[0].denominator%p==0 else tuple(redf(a,p) for a in P)
def plus(a,b,p):
    if a is None:return b
    if b is None:return a
    x,y=a;u,v=b
    if x==u and (y+v)%p==0:return None
    m=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    z=(m*m-x-u)%p;return z,(m*(x-z)-y)%p
def localzeros(Q,p):
    r,s=rc(Q[1]+4*d),rc(Q[1]-4*d)
    assert r is not None and s is not None and r*s==Q[0]
    r,s=redf(r,p),redf(s,p);x,y=pt(Q,p)
    mus=[1] if p%3!=1 else [1,pow(int(primitive_root(p)),(p-1)//3,p)]
    if len(mus)==2:mus.append(mus[1]**2%p)
    zero=set()
    for z in mus:
        m=(r*z+s*pow(z,-1,p))%p
        # The chord through -Q has its residual intersections at -P,P+Q.
        disc=(m**4-6*m*m*x-8*m*y-3*x*x)%p
        for rt in sqrt_mod(disc,p,all_roots=True):
            u=(m*m-x+rt)*pow(2,-1,p)%p;v=(y-m*(u-x))%p
            A=(u,v);B=plus(A,(x,y),p)
            if B is not None and v==B[1]:zero.add(A)
    return zero
T=(F(0),F(4*d));bad=set(factorint(6*d))
S=bad|factors(q1[1]-q2[1])|factors(q1[1]+q2[1])|factors(F(q1[1].denominator*q2[1].denominator))
possible={}
for p in sorted(S-bad):
    Z=localzeros(q1,p)&localzeros(q2,p)
    # Exclude centers outside the cubic-descent coset of the pivot.
    if p%3==1 and p0[1].denominator%p and (p0[1]+4*d).numerator%p:
        Z={P for P in Z if (P[1]+4*d)%p==0 or pow((P[1]+4*d)*pow(redf(p0[1]+4*d,p),-1,p)%p,(p-1)//3,p)==1}
    eq=0
    if Z:
        eq=max(ordp(q1[1]-q2[1],p),ordp(q1[1]+q2[1],p))
        possible[p]=[0,1,2]
    print('good candidate',p,'common zero centers in pivot descent class',sorted(Z),'maximum ordinate coincidence valuation',eq)
for p in sorted(bad-{2,3}):
    def identity(A):return A is None or ordp(A[0],p)<=0
    def coord(A):return 0 if A is None else redf(-A[0]/A[1],p)
    j=next(k for k in [0,1,2] if identity(add(p0,mul(T,-k))))
    assert all(identity(Q) for Q in K)
    s1,s2=map(coord,[q1,q2])
    both=[u for u in range(p) if all(((u+s)**3-u**3)%p==0 for s in [s1,s2])]
    possible[p]=[2 if j else 0] if not both else [0,1,2]
    print('bad prime',p,'pivot component',j,'shift residues',s1,s2,'common vanishing centers',both,'exponents',possible[p])
for p in [2,3]:possible[p]=[0,1,2]
print('residual prime exponents',dict(sorted(possible.items())))
