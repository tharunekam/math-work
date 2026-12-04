"""Exact Q(sqrt(-3)) similarities between two four-site two-distance blocks."""
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
import json
import sympy as S

# Small polynomials are integer coefficient tuples in increasing degree.
def trim(v):
    w=list(v)
    while w and w[-1]==0:w.pop()
    return tuple(w)
def add(p,q):
    return trim((p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0) for i in range(max(len(p),len(q))))
def neg(p):return tuple(-v for v in p)
def sub(p,q):return add(p,neg(q))
def scale(p,k):return trim(k*v for v in p)
def mul(p,q):
    out=[0]*(len(p)+len(q))
    for i,a in enumerate(p):
        for j,b in enumerate(q):out[i+j]+=a*b
    return trim(out)
def val(p,t):
    s=F(0)
    for c in reversed(p):s=s*t+c
    return s
def primitive(p):
    if not p:return p
    d=gcd(*p)
    if p[-1]<0:d=-d
    return tuple(a//d for a in p)
z=S.Symbol('z')
@lru_cache(None)
def roots(p):
    if len(p)<2:return frozenset()
    return frozenset(map(F,S.Poly.from_list(list(reversed(p)),z,domain=S.QQ).ground_roots()))
def ratroots(p):return roots(primitive(p))
def minus(a,b):return tuple(sub(u,v) for u,v in zip(a,b))
def cross(a,b):
    return tuple(sub(mul(a[i],b[j]),mul(a[j],b[i])) for i,j in ((1,2),(2,0),(0,1)))
def dot(a,b):return add(add(mul(a[0],b[0]),mul(a[1],b[1])),mul(a[2],b[2]))
def distinct_reps(forms,fn,num):
    seen=set();out=[]
    for f in forms:
        k=fn(f)
        if k not in seen:
            seen.add(k);out.append(f)
            if len(out)==num:break
    return out
def Q(v):return v[0]**2+3*v[1]**2
RH=[(0,0),(2,0),(1,1),(1,-1)]
TR=[(0,0),(2,0),(-1,1),(-1,-1)]
D=(1,0,3);R=(1,0,-3);I=(0,2)
def Rb(b):
    x,y=b
    return sub(scale(R,x),scale(I,3*y)),add(scale(I,x),scale(R,y))
def affines(A,B):
    forms=[]
    for a in A:
        for b in B:
            bx,by=Rb(b)
            forms.append((scale(sub(bx,scale(D,a[0])),2),scale(sub(by,scale(D,a[1])),6),
                          sub(scale(D,Q(a)+Q(b)),scale(add(scale(bx,a[0]),scale(by,3*a[1])),2))))
    return forms
def forbidden(A,B):
    # All mixed triples. They have determinant linear in the translation.
    out=[]
    for a,b in combinations(A,2):
        dx,dy=b[0]-a[0],b[1]-a[1]
        for site in B:
            x,y=Rb(site)
            out.append((scale(D,-dy),scale(D,dx),add(sub(scale(y,dx),scale(x,dy)),scale(D,dy*a[0]-dx*a[1]))))
    for p,q in combinations(B,2):
        dx,dy=q[0]-p[0],q[1]-p[1]
        x,y=Rb((dx,dy))
        for a in A:
            # det(R(q-p),a-C-Rp); det(R(q-p),Rp)=det(q-p,p)
            out.append((y,neg(x),sub(sub(scale(x,a[1]),scale(y,a[0])),scale(D,dx*p[1]-dy*p[0]))))
    return out

def generics(A,B):
    fs=affines(A,B);forb=forbidden(A,B);result=set();open1=[];open2=[];pruned=Counter()
    for f,g in combinations(fs[:6],2):
        h=minus(f,g)
        assert any(h)
        active=next(p for p in h if p);result.update(ratroots(active))
        if any(not any(cross(h,v)) for v in forb):
            pruned['triples_at_rank_one']+=1;continue
        reps=distinct_reps(fs,lambda v:cross(h,v),6)
        if len(reps)<6:
            open1.append([h,len(reps)]);continue
        for m,n in combinations(reps,2):
            W=cross(h,minus(m,n))
            component=W[2] or next(v for v in W if v)
            result.update(ratroots(component))
            if not W[2]:continue
            if any(not dot(W,v) for v in forb):
                pruned['triples_at_rank_two']+=1;continue
            selected=distinct_reps(fs,lambda v:dot(v,W),6)
            if len(selected)<6:
                open2.append([W,len(selected)]);continue
            polynomials=[dot(v,W) for v in selected]
            for p,q in combinations(polynomials,2):result.update(ratroots(sub(p,q)))
    return result,open1,open2,dict(pruned)

def crossQ(a,b):return tuple(a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1)))
def dotQ(a,b):return sum(p*q for p,q in zip(a,b))
def subtractQ(a,b):return tuple(p-q for p,q in zip(a,b))
def normalizeQ(v):
    pivot=next(a for a in v if a)
    return tuple(a/pivot for a in v)
def realize(A,B,rot,c):
    V=[(c[0]+rot[0]*x-3*rot[1]*y,c[1]+rot[0]*y+rot[1]*x) for x,y in B]
    sites=A+V
    if len(set(sites))!=8:return None
    for a,b,c_ in combinations(sites,3):
        u,v=subtractQ(a,c_),subtractQ(b,c_)
        if u[0]*v[1]==u[1]*v[0]:return None
    odd={Q(subtractQ(a,b)) for a in A for b in V}
    if len(odd)>5 or odd&{4,12}:return None
    return tuple(sorted(V)),sorted(odd)
def at_angle(A,B,t):
    d=F(1)+3*t*t if t is not None else F(1)
    rot=((1-3*t*t)/d,2*t/d) if t is not None else (F(-1),F(0))
    rotated=[(x*rot[0]-3*y*rot[1],x*rot[1]+y*rot[0]) for x,y in B]
    fs=[(2*(p[0]-a[0]),6*(p[1]-a[1]),Q(subtractQ(a,p))) for a in A for p in rotated]
    # All collinear mixed triples give forbidden lines in the translation.
    forbidden_lines=set()
    for fixed,moving,sign in [(A,rotated,1),(rotated,A,-1)]:
        for a,b in combinations(fixed,2):
            dx,dy=subtractQ(b,a)
            for c in moving:
                C=dx*(c[1]-a[1])-dy*(c[0]-a[0])
                forbidden_lines.add(normalizeQ((-sign*F(dy),sign*F(dx),C)))
    first=list(dict.fromkeys(fs))[:6]
    if len(first)<6:return [],{'entire_plane':True}
    locs=set();lines=[]
    for f,g in combinations(first,2):
        h=normalizeQ(subtractQ(f,g))
        if h in forbidden_lines or h[:2]==(0,0):continue
        reps=distinct_reps(fs,lambda v:crossQ(h,v),6)
        if len(reps)<6:
            lines.append(h);continue
        for m,n in combinations(reps,2):
            W=crossQ(h,subtractQ(m,n))
            if W[2]:locs.add((W[0]/W[2],W[1]/W[2]))
    out=[]
    for c in sorted(locs):
        hit=realize(A,B,rot,c)
        if hit:out.append((c,*hit))
    return out,{'lines':lines} if lines else {}

def run(a,b,A,B):
    roots_,open1,open2,pruned=generics(A,B)
    hits={};strata=[]
    for t in sorted(roots_)+[None]:
        ans,unc=at_angle(A,B,t)
        if unc:strata.append((str(t),str(unc)))
        for (c,sites,labels) in ans:hits[sites]=[str(t),list(map(str,c)),list(map(str,labels))]
    return {'seeds':[a,b],'finite_rational_orientations':len(roots_)+1,'pruned_generic_cases':pruned,'open_generic_rank_one':open1,'open_generic_rank_two':open2,'open_exceptions':strata,'valid_distinct_placements':len(hits),'placements':[[[[str(x),str(y)] for x,y in V],v] for V,v in sorted(hits.items())]}
if __name__=='__main__':
    for a,b,A,B in [('rhombus','rhombus',RH,RH),('rhombus','center_triangle',RH,TR),('center_triangle','center_triangle',TR,TR)]:
        print(json.dumps(run(a,b,A,B),sort_keys=True),flush=True)
