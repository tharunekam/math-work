"""Affine normalization of ≤4 cross labels between two directly congruent isosceles triples."""
from itertools import product,permutations,combinations
from collections import Counter, defaultdict
import sympy as S
from fractions import Fraction as F
from math import isqrt,gcd
from functools import lru_cache
import json

def restricted(prefix):
    if len(prefix)==9:
        yield tuple(prefix);return
    for i in range(min(4,max(prefix,default=-1)+2)):
        yield from restricted(prefix+[i])
def canonical(w):
    fs=[]
    for transpose,flip in product((0,1),repeat=2):
        idx=(1,0,2) if flip else (0,1,2)
        p=[w[3*j+i] if transpose else w[3*i+j] for i in idx for j in idx]
        order=list(dict.fromkeys(p))
        fs.append(tuple(order.index(x) for x in p))
    return min(fs)
def enumerate_words():
    for w in restricted([]):
        if max(w)<1:continue
        if any(len({w[k] for k in ix})==1 for ix in [(3*j,3*j+1,3*j+2) for j in range(3)]+[(j,j+3,j+6) for j in range(3)]):continue
        if w==canonical(w):yield w

def det3(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def validconv(P):
    return len(set(P))==len(P) and all(any(all(v>0 for v in ds) or all(v<0 for v in ds)
        for j,b in enumerate(P) if i!=j for ds in [[det3(a,b,c) for k,c in enumerate(P) if k not in (i,j)]])
        for i,a in enumerate(P))
def v3(n):
    if not n:raise ValueError
    n=F(n);a,b=n.numerator,n.denominator;r=0
    while a%3==0:a//=3;r+=1
    while b%3==0:b//=3;r-=1
    return r
def rowcol(w,values):
    c=[values[v] for v in w]
    a=[c[i]-c[3+i] for i in range(3)]
    b=[c[i]+c[3+i]-2*c[6+i] for i in range(3)]
    return a,b
def linear(w):
    rel=[]
    for j in range(4):
        a,b=rowcol(w,[int(i==j) for i in range(4)])
        rel.append(2*a[2]-a[0]-a[1]+b[1]-b[0])
    return rel

from sympy.polys import ring, QQ
R,X,Y=ring('x,y',QQ)
def affine(w):
    n=max(w)+1;l0,l1,l2,l3=linear(w)
    if l3:vals=[0,l3,l3*X,-l1-l2*X];dim=1
    elif l2:vals=[0,l2,-l1,l2*X];dim=n-3
    elif l1:return None
    else:vals=[0,1,X,Y];dim=n-2
    v=[R(v) for v in vals[:n]]
    if len({tuple(sorted(p.items())) for p in v})<n:return None
    return v,dim

def build(w,v):
    a,b=rowcol(w,v);da=a[1]-a[0];na=2*b[2]-b[0]-b[1];tau=b[1]-b[0]
    Q=da*da*na+tau*tau*da
    if not na or not da or not na-3*da or not Q:return
    M=[];L=[]
    for j in (1,2):
        M.append(na*(a[j]**2-a[0]**2)+da*(b[j]**2-b[0]**2))
        L.append(16*na*(v[w[j]]-v[w[0]])-8*na*(a[j]-a[0])-4*(na-da)*(b[j]-b[0]))
    f=[M[0]*L[1]-M[1]*L[0],Q*L[0]**2-64*na*M[0]**2,Q*L[1]**2-64*na*M[1]**2]
    denoms=[na,da,na-3*da,Q]+[p-q for p,q in combinations(v,2)]
    return [z for z in f if z],denoms
def param_value(p,x,y):
    return sum(F(int(v.numerator),int(v.denominator))*F(x)**i*F(y)**j for (i,j),v in p.items())
def rts(p):
    if p<0:return set()
    a,b=isqrt(p.numerator),isqrt(p.denominator)
    if a*a!=p.numerator or b*b!=p.denominator:return set()
    return {F(a,b),-F(a,b)}
def verify(w,v,x,y):
    values=[param_value(p,x,y) for p in v]
    if len(set(values))!=len(values):return []
    a,b=rowcol(w,values);da=a[1]-a[0];na=2*b[2]-b[0]-b[1];tau=b[1]-b[0]
    if not da or not na:return []
    h=na/da;hr=rts(h/3)
    if not hr or h==3:return []
    # Direct-coordinate sign of the apex is chosen positive in both triangles.
    ht=max(hr)
    A=[(F(-1),F()),(F(1),F()),(F(),ht)];res=[]
    def d(s,t):return (s[0]-t[0])**2+3*(s[1]-t[1])**2
    for scale in rts(64/(da**2+tau**2/h)):
        B=[(scale*a[j]/4,(scale*b[j]+2*h-2)/(12*ht)) for j in range(3)]
        if not validconv(A+B):continue
        if [d(B[i],B[j]) for i,j in combinations(range(3),2)]!=[4,1+h,1+h]:continue
        ds=[d(p,q) for p in A for q in B]
        if any(ds[i]-ds[0]!=scale*(values[w[i]]-values[w[0]]) for i in range(9)):continue
        if max(map(v3,ds))>=min(v3(4),v3(1+h)) or len(set(map(v3,ds)))!=1:continue
        res.append({'height':str(ht),'B':[[str(s),str(t)] for s,t in B],'cross':sorted(map(str,set(ds)))})
    return res
@lru_cache(None)
def uni_roots(coeff):
    if len(coeff)<2:return ()
    z=S.symbols('u')
    poly=S.Poly.from_list([S.Rational(a.numerator,a.denominator) for a in reversed(coeff)],z,domain='QQ')
    return tuple(sorted(F(v) for v in poly.ground_roots()))
def project_roots(p,i):
    if not p:raise ValueError
    degree=max(m[i] for m in p);v=[F(0)]*(degree+1)
    for m,c in p.items():
        assert m[1-i]==0
        v[m[i]]=F(int(c.numerator),int(c.denominator))
    return uni_roots(tuple(v))
def normalize(f,den):
    for h in den:
        while not f.is_ground:
            d=f.gcd(h)
            if d.is_ground:break
            f=f.exquo(d)
    return f.monic()
def solve_word(w):
    ap=affine(w)
    if ap is None:return [],[]
    v,dim=ap;info=build(w,v)
    if info is None:return [],[]
    ff,den=info
    ff=[normalize(f,den) for f in ff]
    if any(f.is_ground for f in ff):return [],[]
    if dim==0:return (verify(w,v,0,0) if not ff else []),[]
    if not ff:return [],['plane' if dim==2 else 'line']
    g=ff[0]
    for f in ff[1:]: g=g.gcd(f)
    if dim==1:
        return [hit for x in project_roots(g,0) for hit in verify(w,v,x,0)],[]
    curves=[] if g.is_ground else [str(f) for f,k in g.factor_list()[1]]
    ff=[f.exquo(g) for f in ff]
    if any(f.is_ground for f in ff):return [],curves
    assert len(ff)>=2
    f=ff[0];h=ff[1];k=0
    while not f.gcd(h).is_ground:
        k+=1;assert len(ff)==3;h=ff[1]+k*ff[2]
    # A common rational root has both coordinates roots of the two eliminants.
    sx,sy=S.symbols('x y')
    rx=R(S.resultant(f.as_expr(),h.as_expr(),sy))
    ry=R(S.resultant(f.as_expr(),h.as_expr(),sx))
    if not rx or not ry:raise AssertionError
    return [hit for x in project_roots(rx,0) for y in project_roots(ry,1)
            if all(not param_value(p,x,y) for p in ff) for hit in verify(w,v,x,y)],curves

def full():
    for i,w in enumerate(enumerate_words()):
        hits,open_=solve_word(w)
        if hits or open_:print(json.dumps({'word':''.join(map(str,w)),'points':hits,'curves':open_},sort_keys=True),flush=True)
if __name__=='__main__':full()
