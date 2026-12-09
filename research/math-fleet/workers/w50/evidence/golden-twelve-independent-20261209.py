from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import json
# Real quadratic field, using independent Fraction-pair arithmetic.
z=(F(0),F(0))
def k(a,b=0): return (F(a),F(b))
def a(x,y): return (x[0]+y[0],x[1]+y[1])
def b(x,y): return (x[0]-y[0],x[1]-y[1])
def m(x,y): return (x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def s(x,h): return (x[0]*h,x[1]*h)
def d(x,y):
    n=y[0]*y[0]-5*y[1]*y[1]
    return s(m(x,(y[0],-y[1])),1/n)
def sq(x): return m(x,x)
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
# Different finite-field implementation: multiplication as shift/reduce.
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
results=[]
for name,ids,coeff in CASES:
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
    cand={};nf=0;lines=0;reallines=0;nflines=0;triples=0
    def record(x):
        v=[dist(x,y) for y in V]
        f=set(v)-old
        if z not in v and len(f)<=5:cand[x]=f
    # Use the affine line parametrization x_j = alpha + beta*x_i, then complete the square.
    def linecircle(center,radius,L,R):
        global lines,reallines,nflines,nf
        lines+=1
        if L[1]!=z:
            W=(z,d(R,L[1]));U=(k(1),d(s(L[0],-1),L[1]))
        else:
            W=(d(R,L[0]),z);U=(z,k(1))
        h=Q(U);f=vb(W,center)
        W=va(W,vm(U,d(s(B(f,U),-1),h)))
        T=d(b(m(den,radius),Q(vb(W,center))),h)
        if T!=z and not any(positive(T,e) for e in (1,-1)):return
        reallines+=1
        t=root(T)
        if t is not None:
            record(va(W,vm(U,t)));record(vb(W,vm(U,t)));return
        nflines+=1
        vals=[(d(a(Q(vb(W,v)),m(T,h)),den),d(s(B(vb(W,v),U),2),den)) for v in V]
        if (z,z) not in vals and len({q for q in vals if q[1]!=z or q[0] not in old})<=5:nf+=1
    def row(i,j):
        u=vb(V[j],V[i]);return (s(b(m(J,u[0]),m(H,u[1])),2),s(b(m(G,u[1]),m(H,u[0])),2))
    Fv=list(map(Q,V))
    for i,j in combinations(range(n),2):
        L=row(i,j);R=b(Fv[j],Fv[i])
        for r,t in product(P,repeat=2):linecircle(V[i],r,L,b(R,m(den,b(t,r))))
        for v,r in product(V,P):linecircle(v,r,L,R)
        for h in range(j+1,n):
            M=row(i,h);S=b(Fv[h],Fv[i]);E=b(m(L[0],M[1]),m(L[1],M[0]))
            if E!=z:
                triples+=1;record((d(b(m(R,M[1]),m(L[1],S)),E),d(b(m(L[0],S),m(R,M[0])),E)))
    assert nf==0
    C=sorted(cand);allv=V+C
    edge={(i,j):dist(allv[i],allv[j]) for i,j in combinations(range(len(allv)),2)}
    links={(i,j):edge[n+i,n+j] for i,j in combinations(range(len(C)),2)}
    stats=[]
    for cap in (1,2,3,4,5):
        sizes={};minimum=100;maximum=0
        def visit(chosen,available,labels):
            global minimum,maximum
            size=n+len(chosen);maximum=max(maximum,size);sizes[len(chosen)]=sizes.get(len(chosen),0)+1
            counts={}
            for p,q in combinations(list(range(n))+[n+i for i in chosen],2):
                l=edge[p,q];counts[l]=counts.get(l,0)+1
            minimum=min(minimum,sum(c<=size for c in counts.values()))
            for ix,j in enumerate(available):
                new=labels|cand[C[j]]|({links[i,j] for i in chosen}-old)
                if len(new)<=cap:
                    future=[h for h in available[ix+1:] if len(new|cand[C[h]]|({links[i,h] for i in chosen+[j]}-old))<=cap]
                    visit(chosen+[j],future,new)
        visit([],list(range(len(C))),set());stats.append(dict(cap=cap,max=maximum,sizes=sizes,minRare=minimum))
    result=dict(name=name,lines=lines,reallines=reallines,nflines=nflines,nf=nf,triples=triples,candidate_hist={i:sum(len(f)==i for f in cand.values()) for i in range(6)},stats=stats)
    print(json.dumps(result),flush=True);results.append(result)
