from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
from math import isqrt
import json
# K=Q(sqrt(5)); exact arithmetic
Z=(F(0),F(0)); O=(F(1),F(0))
def K(x,y=0): return F(x),F(y)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[0],-x[1]
def sub(x,y):return add(x,neg(y))
def mul(x,y):return x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def scale(x,n):return x[0]*n,x[1]*n
def div(x,y):
    n=y[0]**2-5*y[1]**2;assert n!=0
    return scale(mul(x,(y[0],-y[1])),1/n)
def va(x,y):return tuple(add(a,b) for a,b in zip(x,y))
def vs(x,y):return tuple(sub(a,b) for a,b in zip(x,y))
def vm(x,c):return tuple(mul(a,c) for a in x)
def dot(x,y):return add(mul(x[0],y[0]),mul(x[1],y[1]))
def det(x,y):return sub(mul(x[0],y[1]),mul(x[1],y[0]))
def positive(x,e):
    a,b=x[0],x[1]*e
    if a>=0 and b>=0:return a>0 or b>0
    if a<=0 and b<=0:return False
    return a*a>5*b*b if a>0 else 5*b*b>a*a
def rsqrt(q):
    if q<0:return None
    p,r=isqrt(q.numerator),isqrt(q.denominator)
    return F(p,r) if p*p==q.numerator and r*r==q.denominator else None
def root(x):
    a,b=x
    if not b:
        h=rsqrt(a)
        if h is not None:return K(h)
        h=rsqrt(a/5)
        return None if h is None else K(0,h)
    r=rsqrt(a*a-5*b*b)
    if r is None:return None
    for w in (r,-r):
        h=rsqrt((a+w)/2)
        if h:
            t=K(h,b/(2*h))
            if mul(t,t)==x:return t
    return None
# Residue reconstruction from F81=F3[x]/(x^4-2x-1).
def digits(x):return [(x//3**i)%3 for i in range(4)]
def enc(v):return sum((v[i]%3)*3**i for i in range(4))
def fm(x,y):
    a=digits(x);b=digits(y);c=[0]*7
    for i,j in product(range(4),repeat=2):c[i+j]+=a[i]*b[j]
    for i in range(6,3,-1):c[i-4]+=c[i];c[i-3]+=2*c[i]
    return enc(c)
def norm(x):
    y=1
    for i in range(10):y=fm(y,x)
    return y
def diff(x,y):return enc([a-b for a,b in zip(digits(x),digits(y))])
CASES=[('A',[0,1,3,5,10,23,27,29,34,43,57],[(1,0),(-1,3),(1,2),(-1,5),(0,1),(1,1),(-1,4)]),('B',[0,1,3,11,14,35,39,43,56,65,71],[(1,0),(8,-3),(4,-1),(11,-4),(15,-5),(1,1),(29,-11)])]
# Polynomial arithmetic for degree <=2 in the line parameter.
def ps(p,q):return tuple(sub(a,b) for a,b in zip(p,q))
def const(x):return x,Z,Z
def irred_candidate(p):
    if p[2]==Z:return None
    c,b=div(p[0],p[2]),div(p[1],p[2]);disc=sub(mul(b,b),scale(c,4))
    if root(disc) is not None:return None
    if not any(positive(disc,e) for e in (1,-1)):return None
    return c,b
# z^2+b*z+c=0
def reduce(p,mb):
    c,b=mb
    return sub(p[0],mul(p[2],c)),sub(p[1],mul(p[2],b))
def printable(x):return str(x)
for name,ids,co in CASES:
    pal=dict(zip([1,2,43,44,75,76,77],[K(F(a)+F(3,2)*b,F(b,2)) for a,b in co]));old=set(pal.values());n=len(ids)
    D=[[Z if i==j else pal[norm(diff(x,y))] for j,y in enumerate(ids)] for i,x in enumerate(ids)]
    def g(i,j):return sub(add(D[0][i],D[0][j]),D[i][j])
    G,H,J=g(1,1),g(1,2),g(2,2);delta=sub(mul(G,J),mul(H,H));den=scale(delta,2)
    assert all(positive(G,e) and positive(delta,e) for e in (1,-1))
    V=[(g(1,i),g(2,i)) for i in range(n)];zero=(Z,Z)
    def L(x):return sub(mul(J,x[0]),mul(H,x[1])),sub(mul(G,x[1]),mul(H,x[0]))
    def B(x,y):return div(dot(L(x),y),den)
    def dist(x,y):return B(vs(x,y),vs(x,y))
    assert all(dist(V[i],V[j])==D[i][j] for i,j in product(range(n),repeat=2))
    max_collinear=max(sum(det(vs(V[j],V[i]),vs(v,V[i]))==Z for v in V) for i,j in combinations(range(n),2))
    lines={}
    for i,j in combinations(range(n),2):
        l=vm(L(vs(V[j],V[i])),K(2));r=sub(dot(L(V[j]),V[j]),dot(L(V[i]),V[i]));p=l[0] if l[0]!=Z else l[1]
        key=tuple(div(v,p) for v in (*l,r));lines.setdefault(key,[]).append((i,j))
    assert max(map(len,lines.values()))==4 and max_collinear<=4
    assert all(len({i for pair in pairs for i in pair})==2*len(pairs) for pairs in lines.values())
    def poly(p,q):
        w=vs(p[0],q[0]);u=vs(p[1],q[1]);return B(w,w),scale(B(w,u),2),B(u,u)
    base=[(v,zero) for v in V];oldp={const(x) for x in old};ex=[]
    for (l0,l1,r),pairs in sorted(lines.items()):
        if len(pairs)!=4:continue
        if l0!=Z: W=(div(r,l0),Z);U=(neg(div(l1,l0)),O)
        else: W=(Z,div(r,l1));U=(O,Z)
        C=sorted({poly((W,U),q) for q in base});assert len(C)==7
        assert max(Counter(p[1] for p in C).values())<=2
        ex.append((W,U,C))
    stats=Counter(); survivors=set();roots_seen=set()
    for i,(W,U,C) in enumerate(ex):
      for j,(w,u,E) in enumerate(ex):
        p,q=next((p,q) for p,q in combinations(E,2) if p[1]!=q[1])
        for r,s in permutations(C,2):
            if r[1]==s[1]:continue
            stats['affine_maps']+=1
            a=div(sub(r[1],s[1]),sub(p[1],q[1]));b=div(sub(sub(r[0],s[0]),sub(p[0],q[0])),sub(p[1],q[1]))
            tr=(va(w,vm(u,b)),vm(u,a));P=(W,U)
            if tr==P:stats['identical_trajectory']+=1;continue
            T=sorted({poly(tr,x) for x in base});assert len(T)==7
            # The specific two matched labels must agree; the affine difference ensures these residuals agree.
            def subst(h):return (add(add(h[0],mul(h[1],b)),mul(h[2],mul(b,b))),mul(a,add(h[1],scale(mul(h[2],b),2))),mul(h[2],mul(a,a)))
            res=ps(subst(p),r);assert res==ps(subst(q),s)
            if res!=(Z,Z,Z):
                mb=irred_candidate(res);mps=set() if mb is None else {mb}
            elif set(T)!=set(C):
                h=next(h for h in T if h not in C)
                mps={mb for k in C if (mb:=irred_candidate(ps(h,k))) is not None}
            else:
                dd=poly(P,tr);choices=set(C)|oldp
                if dd in choices:raise AssertionError('unexpected identity companion')
                mps={mb for k in choices if (mb:=irred_candidate(ps(dd,k))) is not None}
            stats['real_irreducible_candidates']+=len(mps)
            for mb in mps:
                roots_seen.add((i,mb));CR={reduce(h,mb) for h in C};TR={reduce(h,mb) for h in T};OR={(h,Z) for h in old}
                if (CR|TR)&(OR|{(Z,Z)}):continue # forbid old spokes and coincident base sites; K-valued fresh labels allowed
                if len(CR)!=7 or CR!=TR:continue
                stats['palette_matches']+=1
                if reduce(poly(P,tr),mb) not in CR|OR:continue
                stats['compatible_maps']+=1;survivors.add((i,j,a,b,mb))
    # For each anchored minpoly, enumerate mutual-compatible no-old companions.
    groups={}
    for i,j,a,b,mb in survivors:
        w,u,_=ex[j];groups.setdefault((i,mb),set()).add((va(w,vm(u,b)),vm(u,a)))
    max_added=1;clique_hist=Counter();max_examples=[]
    for (i,mb),pts in sorted(groups.items()):
        W,U,C=ex[i];P=(W,U);CR={reduce(h,mb) for h in C};OR={(h,Z) for h in old};allowed=CR|OR
        pts=sorted(pts);adj={(j,k) for j,k in combinations(range(len(pts)),2) if reduce(poly(pts[j],pts[k]),mb) in allowed}
        def visit(chosen,remaining):
            global max_added
            count=1+len(chosen);clique_hist[count]+=1
            if count>max_added:max_added=count
            for pos,j in enumerate(remaining):visit(chosen+[j],[k for k in remaining[pos+1:] if (j,k) in adj])
        visit([],list(range(len(pts))))
    print(json.dumps({'base':name,'exceptional_lines':len(ex),'max_collinear':max_collinear,'stats':dict(stats),'distinct_line_minpoly_candidates':len(roots_seen),'survivors':len(survivors),'anchored_groups':len(groups),'max_added_no_old':max_added,'clique_hist':dict(clique_hist),'witnesses':[str(x) for x in sorted(survivors)]},sort_keys=True),flush=True)
