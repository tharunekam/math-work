"""Local binary and ternary depth, and common good-prime intersection disks."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
from itertools import product
here=Path(__file__).resolve().parent
ls=(here/'weighted_rank4_model.tsv').read_text().splitlines();d=int(ls[0]);p0,p1,p2,*K=[tuple(map(F,l.split())) for l in ls[1:]]
C0=(7*31*37*883*1063)**2
Ds=[int(l) for l in (here/'shift_candidate_twists.tsv').read_text().splitlines()]
cs={t//980317*C0 for t in Ds}
def val(n,p):
    r=0
    while n and n%p==0:r+=1;n//=p
    return r
def mod(x,m):return x.numerator*pow(x.denominator,-1,m)%m
def atgood(Q,A,p):
    m=p*p; x,y=A;u,v=map(lambda t:mod(t,m),Q)
    if (u-x)%p:l=(v-y)*pow(u-x,-1,m)%m
    else:l=(x*x+x*u+u*u)*pow(y+v,-1,m)%m
    w=(l*l-x-u)%m;Y=(l*(x-w)-y)%m;return (Y-y)%m
for p,(x,y) in [(19,(4,7)),(67,(25,22)),(607,(79,400))]:
    m=p*p; h=((x**3+16*d*d-y*y)//p)%p
    v1=set();higher=False
    for a in range(p):
        A=(x+p*a,y+p*((h+3*x*x*a)*pow(2*y,-1,p)%p))
        assert (A[1]**2-A[0]**3-16*d*d)%m==0
        fs=[atgood(Q,A,p) for Q in K[:2]]
        assert all(t%p==0 for t in fs)
        tags={pow(t//p,(p-1)//3,p) for t in fs if t}
        if not tags:higher=True
        if len(tags)==1:v1.update(tags)
    cs={c for c in cs if val(c,p)==0 or higher or (val(c,p)==1 and pow(c//p%p,(p-1)//3,p) in v1)}
    print('p',p,'simultaneous order >=2 lift',higher,'unit chars at order 1',sorted(v1),'remaining',len(cs),flush=True)
# Primitive Z_p projective triples have a chart in which the first unit is 1.
# The minimal integral model is y^2 z + yz^2 = x^3 + a6 z^3.
a6=(d*d-1)//4
def eq(v,m):x,y,z=v;return (y*y*z+y*z*z-x*x*x-a6*z**3)%m
def all_local_charts(p,depth):
    ps=[]
    for k in range(3):
        for a,b in product(range(p),repeat=2):
            t=[a,b];t.insert(k,1)
            if any(t[i]%p for i in range(k)) or eq(t,p):continue
            ps.append((k,t))
    m=p
    for j in range(1,depth):
        M=m*p;vs=[]
        for k,t in ps:
            for a,b in product(range(p),repeat=2):
                q=[a,b];q.insert(k,0);n=[u+m*v for u,v in zip(t,q)]
                if eq(n,M)==0:vs.append((k,n))
        ps=vs;m=M
    return m,ps
def coeff(Q):
    h=isqrt(Q[0].denominator);assert h**2==Q[0].denominator
    return int(Q[0]*h*h),int(Q[1]*h**3),h
def f(q,v,m):
    x,y,z=v;A,B,h=q;u=(B*z-h**3*(8*y+4*z))%m;t=(4*h*h*x-A*z)%m
    return (u**3-3*A*u*t*t-2*B*t**3)%m
for p,depth in [(2,13),(3,7)]:
    m,ps=all_local_charts(p,depth); allowed=set()
    for _,v in ps:
        fs=[f(q,v,m) for q in map(coeff,K[:2])]
        for e in range(3):
            for u in ([1] if p==2 else [1,2,4]):
                ok=True
                for t in fs:
                    if not t:continue
                    h=val(t,p)
                    if h%3!=e or p==3 and depth-h>=2 and t//p**h*pow(u,-1,9)%9 not in (1,8):ok=False;break
                if ok:allowed.add((e,u))
    def cl(c):
        h=val(c,p);w=c//p**h%9 if p==3 else 1
        if p==3 and w in [8,7,5]:w=9-w
        return h%3,w
    cs={c for c in cs if cl(c) in allowed}
    print('p',p,'precision',m,'projective residue points',len(ps),'possible valuations and unit classes',sorted(allowed),'remaining',len(cs),flush=True)
ds=sorted(c//C0*980317 for c in cs);assert 980317 in ds
print('remaining Fermat twists',ds)
(here/'shift_local_twists.tsv').write_text(''.join(str(n)+'\n' for n in ds))
