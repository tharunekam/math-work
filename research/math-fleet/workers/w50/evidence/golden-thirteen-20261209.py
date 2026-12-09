from fractions import Fraction as F
from itertools import combinations,product
import json, sys
from math import isqrt
z=(F(0),F(0))
def k(a,b=0):return F(a),F(b)
def a(x,y):return x[0]+y[0],x[1]+y[1]
def b(x,y):return x[0]-y[0],x[1]-y[1]
def m(x,y):return x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def s(x,h):return x[0]*h,x[1]*h
def d(x,y):return s(m(x,(y[0],-y[1])),1/(y[0]**2-5*y[1]**2))
def sq(x):return m(x,x)
def positive(x,e):
    u,v=x[0],x[1]*e
    if u>=0 and v>=0:return u>0 or v>0
    if u<=0 and v<=0:return False
    return u*u>5*v*v if u>0 else 5*v*v>u*u
def rsqrt(q):
    if q<0:return None
    p,r=isqrt(q.numerator),isqrt(q.denominator)
    return F(p,r) if p*p==q.numerator and r*r==q.denominator else None
def root(x):
    u,v=x
    if not v:
        h=rsqrt(u)
        if h is not None:return k(h)
        h=rsqrt(u/5)
        return None if h is None else k(0,h)
    r=rsqrt(u*u-5*v*v)
    if r is None:return None
    for w in (r,-r):
        h=rsqrt((u+w)/2)
        if h:
            t=k(h,v/(2*h))
            if sq(t)==x:return t
    return None
def ds(x):return [(x//3**i)%3 for i in range(4)]
def enc(x):return sum((v%3)*3**i for i,v in enumerate(x))
def fm(x,y):
    u=ds(x);v=ds(y);out=[0]*4
    for t in v:
        out=[p+t*q for p,q in zip(out,u)]
        c=u[3];u=[c,u[0]+2*c,u[1],u[2]]
    return enc(out)
def norm(x):
    y=1
    for _ in range(10):y=fm(y,x)
    return y
def diff(x,y):return enc([p-q for p,q in zip(ds(x),ds(y))])
CASES=[('A',[0,1,3,5,10,23,27,29,34,43,57],[(1,0),(-1,3),(1,2),(-1,5),(0,1),(1,1),(-1,4)]),('B',[0,1,3,11,14,35,39,43,56,65,71],[(1,0),(8,-3),(4,-1),(11,-4),(15,-5),(1,1),(29,-11)])]
for name,ids,coeff in CASES:
    if len(sys.argv)>1 and sys.argv[1]!=name:continue
    P=[k(2*u+3*v,v) for u,v in coeff];old=set(P);pal=dict(zip([1,2,43,44,75,76,77],P));n=len(ids)
    D=[[pal[norm(diff(i,j))] if i!=j else z for j in ids] for i in ids]
    def g(i,j):return b(a(D[0][i],D[0][j]),D[i][j])
    G,H,J=g(1,1),g(1,2),g(2,2);den=s(b(m(G,J),sq(H)),2)
    V=[(g(1,i),g(2,i)) for i in range(n)]
    def va(x,y):return tuple(a(i,j) for i,j in zip(x,y))
    def vb(x,y):return tuple(b(i,j) for i,j in zip(x,y))
    def vm(x,y):return tuple(m(i,y) for i in x)
    def Q(x):return a(b(m(J,sq(x[0])),s(m(H,m(*x)),2)),m(G,sq(x[1])))
    def B(x,y):return s(b(b(Q(va(x,y)),Q(x)),Q(y)),F(1,2))
    def dist(x,y):return d(Q(vb(x,y)),den)
    assert all(dist(V[i],V[j])==D[i][j] for i,j in product(range(n),repeat=2))
    def row(i,j):
        u=vb(V[j],V[i]);return (s(b(m(J,u[0]),m(H,u[1])),2),s(b(m(G,u[1]),m(H,u[0])),2))
    Fv=list(map(Q,V));lines={}
    for i,j in combinations(range(n),2):
        L=row(i,j);R=b(Fv[j],Fv[i]);pivot=L[0] if L[0]!=z else L[1]
        key=tuple(d(t,pivot) for t in (*L,R));lines.setdefault(key,[]).append((i,j))
    assert all(len({i for pair in pairs for i in pair})==2*len(pairs) for pairs in lines.values())
    # No-old, no-triple case: 11 spokes, at most 6 fresh => at least 5 equal pairs.
    # A bisector has at most four pairs; two distinct bisectors must intersect.
    assert max(map(len,lines.values()))<=4
    cand={};nonfield={};tests=0;realtests=0;nftests=0
    def record(x):
        v=[dist(x,y) for y in V];fresh=set(v)-old
        if z not in v and len(fresh)<=6:cand[x]=fresh
    def linecircle(center,radius,L,R):
        global tests,realtests,nftests
        tests+=1
        if L[1]!=z:W=(z,d(R,L[1]));U=(k(1),d(s(L[0],-1),L[1]))
        else:W=(d(R,L[0]),z);U=(z,k(1))
        h=Q(U);W=va(W,vm(U,d(s(B(vb(W,center),U),-1),h)))
        T=d(b(m(den,radius),Q(vb(W,center))),h)
        if T!=z and not any(positive(T,e) for e in (1,-1)):return
        realtests+=1;t=root(T)
        if t is not None:
            record(va(W,vm(U,t)));record(vb(W,vm(U,t)));return
        nftests+=1
        vals=[(d(a(Q(vb(W,v)),m(T,h)),den),d(s(B(vb(W,v),U),2),den)) for v in V]
        fresh={q for q in vals if q[1]!=z or q[0] not in old}
        if (z,z) not in vals and len(fresh)<=6:
            pivot=U[0] if U[0]!=z else U[1]
            UU=vm(U,d(k(1),pivot));TT=m(T,sq(pivot));nonfield[(W,UU,TT)]=len(fresh)
    for i,j in combinations(range(n),2):
        L=row(i,j);R=b(Fv[j],Fv[i])
        for r,t in product(P,repeat=2):linecircle(V[i],r,L,b(R,m(den,b(t,r))))
    for L0,L1,R in lines:
        for v,r in product(V,P):linecircle(v,r,(L0,L1),R)
    intersections=0
    for (l0,l1,r),(m0,m1,t) in combinations(lines,2):
        E=b(m(l0,m1),m(l1,m0))
        if E!=z:
            intersections+=1;record((d(b(m(r,m1),m(l1,t)),E),d(b(m(l0,t),m(r,m0)),E)))
    print(json.dumps(dict(name=name,distinctBisectors=len(lines),multiplicityHistogram={i:sum(len(v)==i for v in lines.values()) for i in range(1,6)},lineCircleTests=tests,realTests=realtests,nonfieldTests=nftests,bisectorIntersections=intersections,fieldCandidates=len(cand),fieldHistogram={i:sum(len(v)==i for v in cand.values()) for i in range(7)},nonfieldCandidatePairs=len(nonfield),nonfieldFreshHistogram={i:sum(v==i for v in nonfield.values()) for i in range(7)})),flush=True)
    # K-only extension enumeration; prune monotonically by fresh palette size.
    C=sorted(cand); allv=V+C
    edge={(i,j):dist(allv[i],allv[j]) for i,j in combinations(range(len(allv)),2)}
    links={(i,j):edge[n+i,n+j] for i,j in combinations(range(len(C)),2)}
    sizes={};minimum=100;maximum=0;best=None
    def visit(chosen,available,labels):
        global minimum,maximum,best
        size=n+len(chosen);sizes[len(chosen)]=sizes.get(len(chosen),0)+1
        counts={}
        for p,q in combinations(list(range(n))+[n+i for i in chosen],2):
            l=edge[p,q];counts[l]=counts.get(l,0)+1
        rare=sum(c<=size for c in counts.values());minimum=min(minimum,rare)
        if size>maximum:maximum=size;best=(chosen,sorted(counts.values()))
        for ix,j in enumerate(available):
            new=labels|cand[C[j]]|({links[i,j] for i in chosen}-old)
            if len(new)<=6:
                future=[h for h in available[ix+1:] if len(new|cand[C[h]]|({links[i,h] for i in chosen+[j]}-old))<=6]
                visit(chosen+[j],future,new)
    visit([],list(range(len(C))),set())
    print(json.dumps(dict(name=name,fieldOnly={'sizes':sizes,'maximum':maximum,'minRare':minimum,'bestHistogram':best[1],'bestPoints':[[[str(t) for t in u] for u in C[i]] for i in best[0]]})),flush=True)
    # Each nonfield point spends all six fresh labels, including a non-K one.
    # Two points from different quadratic extensions cannot share this same palette.
    radical_classes=[]
    for w,u,t in sorted(nonfield):
        for tc,points in radical_classes:
            rr=root(d(t,tc))
            if rr is not None:
                points.append((w,vm(u,rr)));break
        else:radical_classes.append((t,[(w,u)]))
    totals={};globalmax=0;globalmin=100;groups=0;maxgroup=0;groupHist={};numberFieldCompatible=0
    for tc,points in radical_classes:
        # Coordinates (W,U) encode W+U sqrt(tc). Distances (A,B) analogously.
        ZV=(z,z);V0=[(v,ZV) for v in V];F0=[(v,ZV) for v in C];old0={(t,z) for t in old}
        def qdist(p,q):
            w=vb(p[0],q[0]);u=vb(p[1],q[1]);return (d(a(Q(w),m(tc,Q(u))),den),d(s(B(w,u),2),den))
        groupsByPalette={}
        fieldSpokes={p:frozenset((t,z) for t in cand[p[0]]) for p in F0}
        for w,u in points:
            for uu in (u,vm(u,k(-1))):
                pt=(w,uu);fresh=frozenset(qdist(pt,v) for v in V0)-old0
                assert len(fresh)==6 and any(y!=z for x,y in fresh)
                groupsByPalette.setdefault(fresh,set()).add(pt)
        for fresh,nonpts in groupsByPalette.items():
            groups+=1;maxgroup=max(maxgroup,len(nonpts));groupHist[len(nonpts)]=groupHist.get(len(nonpts),0)+1
            fieldpts=[p for p in F0 if fieldSpokes[p]<=fresh]
            numberFieldCompatible+=len(fieldpts)
            pts=sorted(nonpts)+fieldpts;nn=len(nonpts);pv=V0+pts;palette=old0|fresh
            edges={(i,j):qdist(pv[i],pv[j]) for i,j in combinations(range(len(pv)),2)}
            def clique(chosen,remaining):
                global globalmax,globalmin
                if any(i<nn for i in chosen):
                    size=n+len(chosen);totals[len(chosen)]=totals.get(len(chosen),0)+1;globalmax=max(globalmax,size)
                    hist={}
                    for i,j in combinations(list(range(n))+[n+t for t in chosen],2):
                        l=edges[i,j];hist[l]=hist.get(l,0)+1
                    globalmin=min(globalmin,sum(v<=size for v in hist.values()))
                for ix,j in enumerate(remaining):
                    future=[h for h in remaining[ix+1:] if edges[n+j,n+h] in palette]
                    clique(chosen+[j],future)
            clique([],list(range(len(pts))))
    print(json.dumps(dict(name=name,nonfieldExtensions={'squareClasses':len(radical_classes),'paletteGroups':groups,'maxNonfieldPointsPerGroup':maxgroup,'groupHistogram':groupHist,'fieldCompatibleTotal':numberFieldCompatible,'sizes':totals,'maximum':globalmax,'minRare':globalmin})),flush=True)
