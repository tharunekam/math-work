"""Independent exact height, Cartier and twist audit of the symmetric pair.

Uses explicit formulas only. No producer code or saved Cartier matrices
are imported. Algebraic multiplicities use powers and modular row reduction,
independently of the producer's characteristic-polynomial factorization.
"""
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
import hashlib
import json
import numpy as np
import sympy as s

t=s.symbols('t')
f=t**4+22*t**2-135
q=t**2-4*t+7
l=(t**4-6*t**3+12*t**2-98*t+171)/(3*q)
u=(t**4-6*t**3+48*t**2-98*t-9)/(3*q)
lm=l.subs(t,-t);um=u.subs(t,-t)
D=s.cancel(l**3-lm**3)
h=(t**2-4*t+7)*(t**2+4*t+7)
g=s.Poly(s.cancel(D*h**3),t,domain=s.QQ)
assert g.degree()==17 and s.gcd(g,g.diff()).degree()==0
expected=-s.Rational(4,27)*t*(3*t*t+49)*(t*t-8*t+19)*(t*t+8*t+19)*(t**4+46*t*t+1)*(t**6+t**4-53*t*t+243)
assert s.Poly(expected,t)==g
Vx=f+1024;Vy=(t*t+11)*(f-2048)
lv=(Vy-144*f)/(6*Vx)
A=s.cancel(lm**3-lv**3);B=s.cancel(l**3-lv**3)

def polypair(z):return [s.Poly(p,t,domain=s.QQ) for p in s.fraction(s.cancel(z))]
def height(z):return max(p.degree() for p in polypair(z))
def radical(p):
    return p.exquo(s.gcd(p,p.diff())).monic()
def support(z):
    n,d=polypair(z);return radical(n*d)
def ram(z):
    ans=s.Poly(1,t,domain=s.QQ)
    for p in polypair(z):
        for factor,e in p.sqf_list()[1]:
            if e%3:ans*=factor
    return ans.monic()
branch=s.lcm(ram(A),s.lcm(ram(B),ram(D)))
bad=s.lcm(support(A/D),support(B/D))
common=s.gcd(branch,bad)
def infinity_order(z):
    n,d=polypair(z);return d.degree()-n.degree()
ram_inf=any(infinity_order(z)%3 for z in [A,B,D])
bad_inf=any(infinity_order(z)!=0 for z in [A/D,B/D])
N=branch.degree()+int(ram_inf)
sr=common.degree()+int(ram_inf and bad_inf)
su=bad.degree()-common.degree()+int(bad_inf and not ram_inf)
ha=height(A/D)
assert [N,sr,su,ha]==[66,66,4,30]
def point(a,b):return s.cancel(12*D/(a-b)),s.cancel(36*D*(a+b)/(a-b))
P=point(l,lm);Q=point(u,um)
sl=s.cancel((Q[1]-P[1])/(Q[0]-P[0]))
sx=s.cancel(sl**2-P[0]-Q[0]);sy=s.cancel(sl*(P[0]-sx)-P[1])
degrees=[height(z[1]/(36*D)) for z in [P,Q,(sx,sy)]]
assert degrees==[6,6,8]
disc=s.discriminant(g.as_expr()*f,t)
num,den=s.fraction(disc)
support_primes=[2,3,5,7,11,17,19,37]
for value in [num,den]:
    n=abs(int(value))
    for p in support_primes:
        while n%p==0:n//=p
    assert n==1

def reduced_coefficients(poly,p):
    return np.array([int(poly.nth(i).p)*pow(int(poly.nth(i).q),-1,p)%p for i in range(poly.degree()+1)],dtype=np.int64)
def pmul(a,b,p):return np.convolve(a,b)%p
def ppow(a,n,p):
    out=np.array([1],dtype=np.int64)
    while n:
        if n&1:out=pmul(out,a,p)
        n>>=1
        if n:a=pmul(a,a,p)
    return out
def rank_mod(matrix,p):
    a=[[int(z)%p for z in row] for row in matrix];r=0
    for j in range(len(a[0])):
        k=next((k for k in range(r,len(a)) if a[k][j]),None)
        if k is None:continue
        a[r],a[k]=a[k],a[r]
        iv=pow(a[r][j],-1,p);a[r]=[(z*iv)%p for z in a[r]]
        for k in range(r+1,len(a)):
            c=a[k][j]
            if c:a[k]=[(z-c*v)%p for z,v in zip(a[k],a[r])]
        r+=1
        if r==len(a):break
    return r
def multiplicity(matrix,eigen,p):
    n=len(matrix);b=(matrix-eigen*np.eye(n,dtype=np.int64))%p
    out=np.eye(n,dtype=np.int64);exponent=n
    while exponent:
        if exponent&1:out=(out@b)%p
        exponent>>=1
        if exponent:b=(b@b)%p
    return n-rank_mod(out,p)
def trace(p):
    return p+1-(1+sum(1 if (r:=(x**3-432)%p)==0 else 2 if pow(r,(p-1)//2,p)==1 else 0 for x in range(p)))
def cartier(a,b,k,dimension,p):
    m=(p-1)//3
    poly=pmul(ppow(a,k*m,p),ppow(b,((2*k)%3)*m,p),p)
    return np.array([[poly[index] if 0<=(index:=p*i-j)<len(poly) else 0 for j in range(1,dimension+1)] for i in range(1,dimension+1)],dtype=np.int64)

gf=s.Poly(f,t,domain=s.QQ)
base=[]
for k,n in [(1,5),(2,11)]:
    M=cartier(reduced_coefficients(g,13),np.array([1]),k,n,13)
    base.append([multiplicity(M[np.ix_([i for i in range(n) if (i+1)%2==v],[i for i in range(n) if (i+1)%2==v])],5,13) for v in [0,1]])
assert base==[[0,0],[0,2]] and trace(13)==5
print('base group upper bound and independent height support passed',flush=True)
classes={prod(p**e for p,e in zip(support_primes,es)) for es in product(range(3),repeat=8)}
remaining={1:set(classes),2:set(classes)}
rows=[]
for e,primes in [(1,[13,31,43,61,67,73,79,97,103,109]),(2,[13,31])]:
    for p in primes:
        gr=reduced_coefficients(g,p);fr=reduced_coefficients(gf,p)
        ar=pmul(gr,fr,p) if e==1 else gr
        br=np.array([1],dtype=np.int64) if e==1 else fr
        degree=17+4*e
        matrices=[cartier(ar,br,k,(k*degree+2)//3-1-(4 if e==2 and k==2 else 0),p) for k in [1,2]]
        zeta=pow(int(s.primitive_root(p)),(p-1)//3,p)
        tr=trace(p)
        mu=[sum(multiplicity(M*pow(zeta,j*k,p)%p,tr%p,p) for k,M in enumerate(matrices,1)) for j in range(3)]
        allowed={pow(zeta,j,p) for j,v in enumerate(mu) if v}
        remaining[e]={kap for kap in remaining[e] if pow(kap,-e*((p-1)//3),p) in allowed}
        rows.append({'e':e,'p':p,'generator':zeta,'trace':tr,'multiplicities':mu,'remaining':len(remaining[e])})
        print(rows[-1],flush=True)
assert remaining=={1:{2},2:set()}
def modq(v,p):
    v=s.cancel(v.subs(t,1));n,d=s.fraction(v);return int(n)*pow(int(d),-1,p)%p
special=[tuple(modq(c,5) for c in pair) for pair in [P,Q,(sx,sy)]]
assert special==[(3,2),(4,4),(2,0)]
assert modq(D,5)==3
group5=1+sum((y*y-x*x*x-2)%5==0 for x in range(5) for y in range(5))
assert group5==6
receipt={'status':'independent exact group, support and all-class Cartier audit passed',
    'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'pair_degrees':degrees,'degree_gram':[[6,-2],[-2,6]],'p13_multiplicities':base,
    'bad_prime_support':support_primes,'branch_counts':[N,sr,su],'comparison_height':ha,
    'height_caps':[789,816],'norm_caps':[65,68],
    'saturation_mod5':{'P':special[0],'Q':special[1],'sum':special[2],'group_order':group5},
    'twist_rows':rows,'remaining_classes':{'e1':[2],'e2':[]},
    'full_root_solved':False,'official_root_lean_checker':None}
Path(__file__).with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('all checks passed',flush=True)
