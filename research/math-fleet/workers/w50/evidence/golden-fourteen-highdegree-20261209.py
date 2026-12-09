from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
import json
z=(F(0),F(0)); one=(F(1),F(0))
def k(a,b=0):return F(a),F(b)
def a(x,y):return x[0]+y[0],x[1]+y[1]
def b(x,y):return x[0]-y[0],x[1]-y[1]
def m(x,y):return x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def s(x,h):return x[0]*h,x[1]*h
def d(x,y):return s(m(x,(y[0],-y[1])),1/(y[0]**2-5*y[1]**2))
def sq(x):return m(x,x)
def va(x,y):return tuple(a(i,j) for i,j in zip(x,y))
def vb(x,y):return tuple(b(i,j) for i,j in zip(x,y))
def vm(x,y):return tuple(m(i,y) for i in x)
def ds(x):return [(x//3**i)%3 for i in range(4)]
def enc(x):return sum((v%3)*3**i for i,v in enumerate(x))
def fm(x,y):
    u=ds(x);v=ds(y);out=[0]*4
    for t in v:
        out=[p+t*q for p,q in zip(out,u)];c=u[3];u=[c,u[0]+2*c,u[1],u[2]]
    return enc(out)
def norm(x):
    y=1
    for _ in range(10):y=fm(y,x)
    return y
def diff(x,y):return enc([p-q for p,q in zip(ds(x),ds(y))])
CASES=[('A',[0,1,3,5,10,23,27,29,34,43,57],[(1,0),(-1,3),(1,2),(-1,5),(0,1),(1,1),(-1,4)]),('B',[0,1,3,11,14,35,39,43,56,65,71],[(1,0),(8,-3),(4,-1),(11,-4),(15,-5),(1,1),(29,-11)])]
for name,ids,coeff in CASES:
    P=[k(2*u+3*v,v) for u,v in coeff];old=set(P);pal=dict(zip([1,2,43,44,75,76,77],P));n=len(ids)
    D=[[pal[norm(diff(i,j))] if i!=j else z for j in ids] for i in ids]
    def g(i,j):return b(a(D[0][i],D[0][j]),D[i][j])
    G,H,J=g(1,1),g(1,2),g(2,2);den=s(b(m(G,J),sq(H)),2)
    V=[(g(1,i),g(2,i)) for i in range(n)]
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
    assert max(map(len,lines.values()))==4
    # All-old candidates: subtract three anchor-circle equations.
    L,M=row(0,1),row(0,2);E=b(m(L[0],M[1]),m(L[1],M[0]));assert E!=z
    allold=[]
    for r,t,v in product(P,repeat=3):
        R=b(b(Fv[1],Fv[0]),m(den,b(t,r)));T=b(b(Fv[2],Fv[0]),m(den,b(v,r)))
        x=(d(b(m(R,M[1]),m(L[1],T)),E),d(b(m(L[0],T),m(R,M[0])),E))
        if dist(x,V[0])==r and all(dist(x,y) in old for y in V):allold.append(x)
    assert not allold
    ZV=(z,z)
    def metric(p,q):
        w=vb(p[0],q[0]);u=vb(p[1],q[1]);return d(Q(u),den),d(s(B(w,u),2),den),d(Q(w),den)
    base=[(v,ZV) for v in V];oldpoly={(z,z,p) for p in P}
    exceptional=[]
    for (l0,l1,r),pairs in lines.items():
        if len(pairs)!=4:continue
        if l1!=z:W=(z,d(r,l1));U=(one,d(s(l0,-1),l1))
        else:W=(d(r,l0),z);U=(z,one)
        C=set(metric((W,U),p) for p in base);assert len(C)==7
        assert len({c[0] for c in C})==1 and len({c[1] for c in C})>1
        exceptional.append((W,U,C))
    results=[]
    for h,(W,U,C) in enumerate(exceptional):
        trajectories=set();mapcount=[]
        for j,(w,u,c) in enumerate(exceptional):
            p,q=next((p,q) for p,q in combinations(sorted(c),2) if p[1]!=q[1]);count=0
            for r,t in permutations(sorted(C),2):
                if r[1]==t[1]:continue
                alpha=d(b(r[1],t[1]),b(p[1],q[1]));beta=d(b(d(r[1],alpha),p[1]),s(p[0],2))
                trajectory=(va(w,vm(u,beta)),vm(u,alpha))
                if set(metric(trajectory,x) for x in base)==C:
                    trajectories.add(trajectory);count+=1
            mapcount.append(count)
        assert (W,U) in trajectories
        others=sorted(trajectories-{(W,U)})
        palette=oldpoly|C;hist=Counter();minrare=100;maxsites=0
        def visit(chosen,remaining):
            global minrare,maxsites
            vv=base+chosen;counts=Counter(metric(p,q) for p,q in combinations(vv,2));assert set(counts)==palette
            size=len(vv);hist[size]+=1;minrare=min(minrare,sum(v<=size for v in counts.values()));maxsites=max(maxsites,size)
            for i,p in enumerate(remaining):
                if all(metric(p,q) in palette for q in chosen):visit(chosen+[p],remaining[i+1:])
        visit([(W,U)],others)
        results.append(dict(line=h,maps=mapcount,trajectories=len(trajectories),cliques=dict(hist),maximum=maxsites,minRare=minrare))
    print(json.dumps(dict(name=name,allOld=0,exceptionalLines=len(exceptional),results=results),sort_keys=True))
