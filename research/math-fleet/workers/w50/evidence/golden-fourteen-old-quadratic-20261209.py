from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from collections import Counter
import json
Z=(F(0),F(0)); O=(F(1),F(0))
def k(a,b=0):return F(a),F(b)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def mul(x,y):return x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def scale(x,c):return x[0]*c,x[1]*c
def div(x,y):return scale(mul(x,(y[0],-y[1])),1/(y[0]**2-5*y[1]**2))
def sq(x):return mul(x,x)
def pos(x,e):
    a,b=x[0],e*x[1]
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
        if h is not None:return k(h)
        h=rsqrt(a/5)
        return None if h is None else k(0,h)
    r=rsqrt(a*a-5*b*b)
    if r is not None:
        for w in (r,-r):
            h=rsqrt((a+w)/2)
            if h:
                t=k(h,b/(2*h))
                if sq(t)==x:return t
    return None
def va(x,y):return tuple(map(add,x,y))
def vs(x,y):return tuple(map(sub,x,y))
def vm(x,c):return tuple(mul(v,c) for v in x)
def digits(x):return [(x//3**i)%3 for i in range(4)]
def enc(v):return sum((t%3)*3**i for i,t in enumerate(v))
def fm(x,y):
    a=digits(x);out=[0]*4
    for t in digits(y):
        out=[p+t*q for p,q in zip(out,a)]
        c=a[3];a=[c,a[0]+2*c,a[1],a[2]]
    return enc(out)
def normdiff(x,y):
    x=enc([a-b for a,b in zip(digits(x),digits(y))]);v=1
    for _ in range(10):v=fm(v,x)
    return v
CASES=[('A',[0,1,3,5,10,23,27,29,34,43,57],[(1,0),(-1,3),(1,2),(-1,5),(0,1),(1,1),(-1,4)]),('B',[0,1,3,11,14,35,39,43,56,65,71],[(1,0),(8,-3),(4,-1),(11,-4),(15,-5),(1,1),(29,-11)])]
def run(name,ids,coeff):
    P=[k(2*u+3*v,v) for u,v in coeff];old=set(P);pal=dict(zip([1,2,43,44,75,76,77],P));n=len(ids)
    D=[[pal[normdiff(i,j)] if i!=j else Z for j in ids] for i in ids]
    def g(i,j):return sub(add(D[0][i],D[0][j]),D[i][j])
    G,H,J=g(1,1),g(1,2),g(2,2);den=scale(sub(mul(G,J),sq(H)),2)
    V=[(g(1,i),g(2,i)) for i in range(n)];zero=(Z,Z)
    assert all(pos(G,e) and pos(den,e) for e in (1,-1))
    def B(x,y):return add(sub(mul(J,mul(x[0],y[0])),mul(H,add(mul(x[0],y[1]),mul(x[1],y[0])))),mul(G,mul(x[1],y[1])))
    def Q(x):return B(x,x)
    def dist(x,y):return div(Q(vs(x,y)),den)
    assert all(dist(V[i],V[j])==D[i][j] for i,j in product(range(n),repeat=2))
    OLD=frozenset((a,Z) for a in old)
    def emb(v):return (v,zero)
    def dx(x,y,R):
        w=vs(x[0],y[0]);u=vs(x[1],y[1]);return div(add(Q(w),mul(R,Q(u))),den),div(scale(B(w,u),2),den)
    Fv=list(map(Q,V));raw=[];axes={}
    for i,j in combinations(range(n),2):
        u=vs(V[j],V[i]);L=(scale(sub(mul(J,u[0]),mul(H,u[1])),2),scale(sub(mul(G,u[1]),mul(H,u[0])),2));R=sub(Fv[j],Fv[i]);p=L[0] if L[0]!=Z else L[1];key=tuple(div(x,p) for x in (*L,R));raw.append((i,j,L,R));axes.setdefault(key,[]).append((i,j))
    assert max(map(len,axes.values()))==4
    classes=[];radicals={};stats=Counter();rational={}
    def record(x):
        v=[dist(x,y) for y in V];f=set(v)-old
        if Z not in v and len(f)<=3:rational[x]=frozenset((a,Z) for a in f)
    def linecircle(center,radius,L,R):
        stats['assignments']+=1
        if L[1]!=Z:W=(Z,div(R,L[1]));U=(O,div(scale(L[0],-1),L[1]))
        else:W=(div(R,L[0]),Z);U=(Z,O)
        h=Q(U);W=va(W,vm(U,div(scale(B(vs(W,center),U),-1),h)))
        T=div(sub(mul(den,radius),Q(vs(W,center))),h)
        if T!=Z and not any(pos(T,e) for e in (1,-1)):return
        t=root(T)
        if t is not None:record(va(W,vm(U,t)));record(vs(W,vm(U,t)));return
        stats['nonsquare']+=1
        vals=[(div(add(Q(vs(W,v)),mul(T,h)),den),div(scale(B(vs(W,v),U),2),den)) for v in V]
        f=frozenset(vals)-OLD
        if (Z,Z) in vals or len(f)>7:return
        assert OLD.intersection(vals) and len(f)>=4
        stats['accepted'+str(len(f))]+=1
        if T not in radicals:
            for i,(R,_) in enumerate(classes):
                t=root(div(T,R))
                if t is not None:radicals[T]=(i,t);break
            else:
                radicals[T]=(len(classes),O);classes.append((T,{}))
        i,t=radicals[T];R,points=classes[i]
        for sign in (1,-1):
            v=vm(U,scale(t,sign));x=(W,v)
            f=frozenset(dx(x,emb(p),R) for p in V)-OLD
            assert len(f)<=7 and (Z,Z) not in f
            points[x]=f
    for i,j,L,R in raw:
        for r,t in product(P,repeat=2):linecircle(V[i],r,L,sub(R,mul(den,sub(t,r))))
        for v,r in product(V,P):linecircle(v,r,L,R)
    for (A,B1,R),(C,D1,S) in combinations(axes,2):
        E=sub(mul(A,D1),mul(B1,C))
        if E!=Z:record((div(sub(mul(R,D1),mul(B1,S)),E),div(sub(mul(A,S),mul(R,C)),E)))
    assert all(len(f)>0 for f in rational.values())
    hist=Counter(len(f) for _,pts in classes for f in pts.values())
    print(json.dumps(dict(base=name,stage='candidate',stats=stats,classes=len(classes),quadratic_points=sum(hist.values()),fresh_hist=hist,rational_hist=Counter(map(len,rational.values()))),sort_keys=True),flush=True)
    # Count old-spoke quadratic / rational companion compatibility, including mutual distance.
    # All added quadratic points lie in one field (common-field lemma); rational points need <=3 fresh K labels.
    totals=Counter();size_hist=Counter();best=None;maxsize=0;minrare=100;classhist=Counter();basecounts=Counter((D[i][j],Z) for i,j in combinations(range(n),2))
    for R,points in classes:
        NF=list(points);fs=list(points.values());C=NF+[emb(x) for x in rational];FRESH=fs+list(rational.values());edges={}
        classhist[len(NF)]+=1
        spoke_counts=[Counter(dx(x,emb(v),R) for v in V) for x in C]
        for i,j in combinations(range(len(C)),2):
            if i>=len(NF):continue
            p=FRESH[i]|FRESH[j]
            if len(p)>7:continue
            totals['palette_compatible_'+('QQ' if j<len(NF) else 'QK')]+=1
            d=dx(C[i],C[j],R);new=p|({d}-OLD)
            if len(new)>7:continue
            assert d!=(Z,Z)
            edges[i,j]=d
            totals['edge_compatible_'+('QQ' if j<len(NF) else 'QK')]+=1
        for i in range(len(NF),len(C)):
            for j in range(i+1,len(C)):
                if len(FRESH[i]|FRESH[j])<=7:edges[i,j]=dx(C[i],C[j],R)
        def visit(chosen,avail,labels):
            nonlocal maxsize,minrare,best
            if chosen:
                size=n+len(chosen);size_hist[size]+=1
                counts=basecounts.copy()
                for i in chosen:counts.update(spoke_counts[i])
                counts.update(edges[i,j] for i,j in combinations(chosen,2))
                rare=sum(v<=size for v in counts.values())
                assert len(counts)<=14 and sum(counts.values())==size*(size-1)//2
                minrare=min(minrare,rare)
                if size>maxsize:
                    maxsize=size;best=dict(histogram=sorted(counts.values()),radicand=str(R),points=[str(C[i]) for i in chosen])
            for ix,j in enumerate(avail):
                if not chosen and j>=len(NF):break
                if any((i,j) not in edges for i in chosen):continue
                new=labels|FRESH[j]|({edges[i,j] for i in chosen}-OLD)
                if len(new)>7:continue
                future=[h for h in avail[ix+1:] if (j,h) in edges and len(new|FRESH[h]|({edges[j,h]}-OLD))<=7]
                visit(chosen+[j],future,new)
        visit([],list(range(len(C))),frozenset())
    print(json.dumps(dict(base=name,stage='old-spoke-and-rational',pair_counts=totals,class_sizes=classhist,subsets=size_hist,max_sites=maxsize,minrare=minrare,witness=best),sort_keys=True),flush=True)
if __name__=="__main__":
    import sys
    for c in CASES:
        if len(sys.argv)==1 or c[0] in sys.argv[1:]:run(*c)
