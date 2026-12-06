from math import prod
from sympy import symbols, cancel,factor,Poly,gcd,degree
t=symbols('t')
a=(t*t+2*t-1)/(1+t*t)
c=(-t*t+2*t+1)/(1+t*t)
u=cancel(a*c);v=cancel((c*c-a*a)/2)
N=t**4-6*t*t+1;D=(1+t*t)**2
L=cancel(4*(4*u*u-1)/u);A=cancel((4*u*u+1)**2/u**2);B=cancel(L*L*v*v)
marks=[a,-a,1,-1,c,-c,1/(4*u)]
S=(N*D)**2
Z=[]
for z in marks:
 X=cancel(L*(z-u));v=cancel(S*(A+X+B/X));Z.append(v)

from sympy import factor_list
E=(4*N*N+D*D)**2-32*N*(4*N*N-D*D)*t*(1-t*t)
F=(4*N*N+D*D)**2+32*N*(4*N*N-D*D)*t*(1-t*t)

from math import isqrt
from itertools import combinations
def poly(x):return Poly(x,t,domain='QQ')
def root(poly0):
    cc,fs=poly0.factor_list()
    assert all(not e%2 for f,e in fs)
    assert cc.q==1 and isqrt(cc.p)**2==cc
    r=poly(isqrt(cc.p))
    for f,e in fs:r*=f**(e//2)
    assert r**2==poly0
    return r.as_expr()
E,F=map(lambda z:poly(z).as_expr(),(E,F))
P=[(z,root(poly(z*(z-E)*(z-F)))) for z in Z]
def add(P,Q):
    x,y=P;u,v=Q
    if x==u:
        if y+v==0:return None
        s=cancel((3*x*x-2*(E+F)*x+E*F)/(2*y))
    else:s=cancel((v-y)/(u-x))
    z=cancel(s*s+E+F-x-u)
    return z,cancel(s*(x-z)-y)
def heightx(x):
    N,D=map(poly,cancel(x).as_numer_denom())
    H=max(N.degree(),D.degree()+16)
    finite=sum(gcd(poly(r-s),N-D*poly(r)).degree() for r,s in [(0,E),(0,F),(E,F)])
    # At infinity E and F have leading coefficient 25, while 0 is simple.
    at_infty=(D.degree()==H-16 and (N-D*poly(E)).degree()<H)
    return 2*H-finite-int(at_infty)
ht=[heightx(z) for z,y in P]
print('twiceheights',ht,flush=True)
base=[0,1,2,3,5]
from sympy import Matrix
G=Matrix(5,5,lambda i,j:ht[base[i]]*2 if i==j else 0)
for i,j in combinations(range(5),2):
    Q=add(P[base[i]],P[base[j]])
    G[i,j]=G[j,i]=heightx(Q[0])-ht[base[i]]-ht[base[j]]
print('four times gram',G.tolist(),'det',G.det(),flush=True)
assert G.det()==35831808 and all(G[:j,:j].det()>0 for j in range(1,6))
assert all(64*G.inv()[j,j]<4 for j in range(5))
print('inverse',G.inv(),flush=True)

from itertools import product
branch=[(poly(r-s),r,s) for r,s in [(0,E),(0,F),(E,F)]]
bad=[]
for f,r,s in branch:
    for fact,e in f.factor_list()[1]:
        assert e==1
        bad.append((fact,r,s,fact.degree()))
bad.append((None,E,F,1))
def component(P):
    if P is None:return 0
    x,y=P
    N,D=map(poly,cancel(x).as_numer_denom())
    H=max(N.degree(),D.degree()+16)
    v=0
    for j,(f,r,s,d) in enumerate(bad):
        diff=N-D*poly(r)
        node=(not diff.rem(f)) if f is not None else (D.degree()==H-16 and diff.degree()<H)
        if node:v|=1<<j
    return v
Pd=[component(P[i]) for i in base]
Td=[component(T) for T in [None,(0,0),(E,0),(F,0)]]
assert sum(z[3] for z in bad)==48
print('bad',[(str(f.as_expr())[:45] if f else 'infty',d) for f,r,s,d in bad],flush=True)
print('masks',Pd,Td,flush=True)
integral=[]
from collections import Counter
hist=Counter()
for v in product(range(-1,2),repeat=5):
    if next((x for x in v if x),0)!=1:continue
    Q=int((Matrix([v])*G*Matrix(v))[0])
    if Q>64:continue
    for j,mask in enumerate(Td):
        for a,b in zip(v,Pd):
            if a%2:mask^=b
        depth=sum(d for k,(f,r,s,d) in enumerate(bad) if mask>>k&1)
        fourH=Q+2*depth
        assert fourH>=64 and fourH%4==0
        if fourH==64:
            integral.append((list(v),j));hist[Q]+=1
print('integral',len(integral),hist,integral,flush=True)

from fractions import Fraction
from sympy import Rational, interpolate
def evaluate(P,z):
    return tuple(Fraction(poly(r).eval(z)) for r in P)
def add_numbers(P,Q,e,f):
    if P is None:return Q
    if Q is None:return P
    x,y=P;z,w=Q
    if x==z:
        if y+w==0:return None
        slope=(3*x*x-2*(e+f)*x+e*f)/(2*y)
    else:slope=(y-w)/(x-z)
    u=slope*slope+e+f-x-z
    return (u,slope*(x-u)-y)
def interpolation(values):
    # Forward differences at consecutive points, starting at t=2.
    from math import factorial
    differences=list(values[:17]);result=poly(0);term=poly(1)
    for k in range(17):
        z=differences[0]/factorial(k)
        result+=term*Rational(z.numerator,z.denominator)
        differences=[v-u for u,v in zip(differences,differences[1:])]
        term*=poly(t-(2+k))
    return result
word_values=[[] for _ in integral]
for z in range(2,21):
    e,f=Fraction(poly(E).eval(z)),Fraction(poly(F).eval(z))
    bases=[evaluate(P[i],z) for i in base]
    for j,(word,ti) in enumerate(integral):
        assert ti==0
        point=None
        for k,v in enumerate(word):
            if v:
                x,y=bases[k];point=add_numbers(point,(x,v*y),e,f)
        assert point
        word_values[j].append(point[0])
forms=[]
for row in word_values:
    h=interpolation(row)
    assert all(h.eval(z)==Rational(x.numerator,x.denominator) for z,x in zip(range(2,21),row))
    assert all(v.q==1 for v in h.all_coeffs())
    assert h.degree()<=16
    forms.append(h)
assert len(set(map(str,forms)))==11
Zpol=set(map(str,[poly(z) for z in Z]))
assert len(Zpol)==7 and Zpol.issubset(set(map(str,forms)))
from math import prod
def gcdnum(f,g):
    res=int(f.resultant(g))
    primes=factorint(abs(res))
    def ev(coeffs,x,q):
        r=0
        for a in coeffs:r=(r*x+a)%q
        return r
    def bound(p):
        aa=[int(x) for x in f.all_coeffs()];bb=[int(x) for x in g.all_coeffs()]
        q=1;live=[(0,0),(1,0)]
        while live:
            nxt=[]
            for k,x in live:
                for y in range(x,p*q,q):
                    if k and y%p:continue
                    if ev(aa[::-1] if k else aa,y,p*q)==ev(bb[::-1] if k else bb,y,p*q)==0:
                        nxt.append((k,y))
            if not nxt:return q
            live=nxt;q*=p
    return prod(bound(int(p)) for p in primes)
from sympy import factorint
from math import gcd as igcd
def hom(f,m,n):
    z=0
    for k in range(17):z+=int(f.nth(k))*m**k*n**(16-k)
    return z
allroutes=[];tot=0
for wi,h in enumerate(forms):
    assert h.degree()==16
    C=max(gcdnum(h,poly(E)),gcdnum(h,poly(F)))
    height=sum(abs(int(x)) for x in h.all_coeffs())
    nmax=1
    while 128*(nmax+1)**8<C*height:nmax+=1
    factors=0;eligible=0
    for n in range(2,nmax+1):
        for m in range(1,n):
            if igcd(m,n)!=1:continue
            p,q=sorted([hom(poly(r),m,n) for r in (E,F)])
            W=hom(h,m,n)
            if W<=2*q:continue
            eligible+=1
            for k in range(2,(W-1)//q+1):
                factors+=1
                if k*(W-p)%(W-k*p)==k*(W-q)%(W-k*q)==0:
                    allroutes.append([wi,m,n,k])
    tot+=factors
    print('form',integral[wi][0], 'new',str(h) not in Zpol,'C',C,'size',height,'nmax',nmax,'eligible',eligible,'k',factors,flush=True)
print('full integral section chart roots',allroutes,'first factors',tot,flush=True)
print('coefficient records',[[int(x) for x in h.all_coeffs()] for h in forms],flush=True)

from pathlib import Path
import json
assert [[int(x) for x in h.all_coeffs()] for h in forms]==json.loads(Path(__file__).with_name('regular-section-coordinates.json').read_text())
assert len(integral)==11 and not allroutes and tot==73
