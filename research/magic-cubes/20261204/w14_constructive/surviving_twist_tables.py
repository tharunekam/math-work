"""Sieve source points on the sole possible twist using both unbounded shifts."""
from fractions import Fraction as F
from pathlib import Path
from sympy import primerange
from array import array
import struct,sys
from weighted_completion_verify import rc
here=Path(__file__).resolve().parent;H=int(sys.argv[1]);S=2*H+1
ls=(here/'weighted_rank4_model.tsv').read_text().splitlines();d=int(ls[0]);p0,p1,p2,*K=[tuple(map(F,l.split())) for l in ls[1:]]
beta=980317;U=7*31*37*883*1063;c=U**2
Gs=[(F(75409),F(3695041)),(F(161148),F(61397388)),(F(904908),F(860567508)),(F(182994721,1024),F(2383732503503,32768))]
assert all(y*y==x*x*x-432*beta*beta for x,y in Gs)
params=[]
for x,y in K[:2]:
    r,s=rc(y+4*d),rc(y-4*d);N=r*r+r*s+s*s
    params.append((r+s,N,F(3*c,2*U**3)*N))
def build(p):
    def m(a):return a.numerator*pow(a.denominator,-1,p)%p
    def pt(a):return None if a is None or a[0].denominator%p==0 else tuple(map(m,a))
    def plus(a,b):
        if a is None:return b
        if b is None:return a
        x,y=a;u,v=b
        if x==u and (y+v)%p==0:return None
        g=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
        z=(g*g-x-u)%p;return z,(g*(x-z)-y)%p
    def subgroup(bs):
        out={None}
        for v in bs:
            if v in out:continue
            a=v;vs=list(out)
            while a not in out:vs.extend(plus(a,z) for z in out);a=plus(a,v)
            out=set(vs)
        return out
    qs=list(map(pt,K));ng=list(map(pt,Gs));Qstar=subgroup(ng)
    if None in qs[:2] or any(u.denominator%p==0 for vv in params for u in vv):return
    tr=[[m(x) for x in v] for v in params]
    if any(n==0 or lam==0 for a,n,lam in tr):return
    def yval(P,Q,coeff):
        a,n,lam=coeff;x,y=Q
        if P is None or P==(x,-y%p):return 3*a*lam%p
        u,v=P;g=(-3*x*x*pow(2*y,-1,p)%p if u==x else (y-v)*pow(u-x,-1,p)%p)
        return None if g==a else lam*(6*n*pow(g-a,-1,p)+3*a)%p
    yrs={None if R is None else R[1] for R in Qstar};allowed=set()
    for w in subgroup(qs):
        P=plus(pt(p0),w)
        if yval(P,qs[1],tr[1]) in yrs:allowed.add(yval(P,qs[0],tr[0]))
    isok=lambda R:(None if R is None else R[1]) in allowed
    pts=[None]+sorted(Qstar-{None});i0={a:i for i,a in enumerate(pts)}
    frac=sum(map(isok,pts))/len(pts)
    if frac>=0.94:return
    mult=[]
    for g in ng:
        arr={0:None}
        for k in range(1,H+1):
            v=plus(arr[k-1],g);arr[k]=v;arr[-k]=None if v is None else (v[0],-v[1]%p)
        mult.append([arr[k] for k in range(-H,H+1)])
    l=array('H',(i0[plus(a,b)] for a in mult[0] for b in mult[1]))
    r=array('H',(i0[plus(a,b)] for a in mult[2] for b in mult[3]))
    ok=bytes(isok(plus(a,b)) for a in pts for b in pts)
    return frac,p,len(pts),l,r,ok
tables=[]
for pp in primerange(5,360):
    p=int(pp)
    if 6*d*beta%p==0:continue
    z=build(p)
    if z:tables.append(z)
tables.sort(key=lambda q:q[:2])
pref=here/f'source_{H}'
with pref.with_suffix('.bin').open('wb') as f:
    f.write(struct.pack('=III',H,S,len(tables)))
    for frac,p,n,l,r,ok in tables:
        f.write(struct.pack('=II',p,n));l.tofile(f);r.tofile(f);f.write(ok)
print('source cube-free twist',beta,'box',H,'primes',len(tables),'local cyclic-group-image pass proportions',[(p,round(q,4)) for q,p,*r in tables])
