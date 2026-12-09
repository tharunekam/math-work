from itertools import combinations, product
from math import gcd
import json
# arithmetic in Z[sqrt(5)] with rational normalization for candidates
Z=(0,0)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def mul(a,b):return (a[0]*b[0]+5*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def sc(a,k):return (a[0]*k,a[1]*k)
def sq(a):return mul(a,a)
def ratio(a,b):
    c=(b[0],-b[1]);p=mul(a,c);q=mul(b,c);assert q[1]==0 and q[0]!=0
    g=gcd(gcd(*p),q[0])*(1 if q[0]>0 else -1)
    return (p[0]//g,p[1]//g,q[0]//g)
# independent polynomial multiplication via convolution and x^4=1+2*x
# (encoding matches the previous input census)
def digits(x):return [(x//3**i)%3 for i in range(4)]
def enc(a):return sum((a[i]%3)*3**i for i in range(4))
def diff(a,b):return enc([u-v for u,v in zip(digits(a),digits(b))])
def fm(a,b):
    c=[0]*7
    for i,u in enumerate(digits(a)):
        for j,v in enumerate(digits(b)):c[i+j]+=u*v
    for k in range(6,3,-1):c[k-4]+=c[k];c[k-3]+=2*c[k]
    return enc(c)
def norm(a):
    r=1
    for _ in range(10):r=fm(r,a)
    return r
cases=[('A',[0,1,3,5,10,23,27,29,34,43,57],[(1,0),(-1,3),(1,2),(-1,5),(0,1),(1,1),(-1,4)]),('B',[0,1,3,11,14,35,39,43,56,65,71],[(1,0),(8,-3),(4,-1),(11,-4),(15,-5),(1,1),(29,-11)])]
for name,pts,vs in cases:
    pal={l:(2*a+3*b,b) for l,(a,b) in zip([1,2,43,44,75,76,77],vs)};P=list(pal.values());n=len(pts)
    d=[[pal[norm(diff(a,b))] if a!=b else Z for b in pts] for a in pts]
    def g(i,j):return sub(add(d[0][i],d[0][j]),d[i][j])
    G,H,J=g(1,1),g(1,2),g(2,2);D=sub(mul(G,J),sq(H));den=sc(D,2)
    X=[g(1,i) for i in range(n)];Y=[g(2,i) for i in range(n)]
    def Q(x,y):return add(sub(mul(J,sq(x)),sc(mul(H,mul(x,y)),2)),mul(G,sq(y)))
    for i,j in product(range(n),repeat=2):assert Q(sub(X[i],X[j]),sub(Y[i],Y[j]))==mul(den,d[i][j])
    F=[Q(x,y) for x,y in zip(X,Y)];seen={};counts=[0,0,0]
    for i,j,k in combinations(range(n),3):
        def row(j):
            dx,dy=sub(X[j],X[i]),sub(Y[j],Y[i]);return sc(sub(mul(J,dx),mul(H,dy)),2),sc(sub(mul(G,dy),mul(H,dx)),2)
        a,b=row(j);c,e=row(k);E=sub(mul(a,e),mul(b,c))
        if E==Z:continue
        counts[0]+=1;dd=mul(den,sq(E));old={mul(dd,p) for p in P}
        def solve(r,s,t):
            R=sub(sub(F[j],F[i]),mul(den,sub(s,r)));S=sub(sub(F[k],F[i]),mul(den,sub(t,r)))
            return sub(mul(R,e),mul(b,S)),sub(mul(a,S),mul(c,R))
        def ds(u,v,h):return Q(sub(u,mul(E,X[h])),sub(v,mul(E,Y[h])))
        def record(u,v):
            vals=[ds(u,v,h) for h in range(n)]
            if Z in vals:return
            fresh=set(vals)-old
            if len(fresh)>3:return
            xy=(ratio(u,E),ratio(v,E));f=frozenset(ratio(q,dd) for q in fresh)
            assert xy not in seen or seen[xy]==f;seen[xy]=f
        record(*solve(Z,Z,Z))
        for r,s,t in product(P,repeat=3):
            counts[1]+=1;u,v=solve(r,s,t)
            if ds(u,v,i)!=mul(dd,r):continue
            assert ds(u,v,j)==mul(dd,s) and ds(u,v,k)==mul(dd,t)
            counts[2]+=1;record(u,v)
    print(name,'counts',counts,'candidates', {k:sum(len(v)==k for v in seen.values()) for k in range(4)})
    # rational arithmetic for pair distances; integer numerator and denominator scaling
    def pair(x,y):
        (a,b,c),(d,e,f)=x;(p,q,r),(s,t,u)=y
        v=(a*r-p*c,b*r-q*c);w=(d*u-s*f,e*u-t*f)
        # common denominator c*r*f*u
        v=sc(v,f*u);w=sc(w,c*r);return ratio(Q(v,w),sc(den,(c*r*f*u)**2))
    old=frozenset((a,b,1) for a,b in P)
    cand=list(sorted(seen));spokes=[seen[x] for x in cand];links={(i,j):pair(cand[i],cand[j]) for i,j in combinations(range(len(cand)),2)}
    for budget in (2,3):
        sizes={};maximal=[]
        def rec(chosen,available,labels):
            sizes[len(chosen)]=sizes.get(len(chosen),0)+1
            if not maximal or len(chosen)>len(maximal[0]):maximal[:]=[chosen]
            elif len(chosen)==len(maximal[0]):maximal.append(chosen)
            for j in available:
                new=labels|spokes[j]|{links[i,j] for i in chosen};new=new-old
                if len(new)<=budget:rec(chosen+[j],[h for h in available if h>j],new)
        rec([],list(range(len(cand))),frozenset());print('budget',budget,'sizes',sizes,'maximal',maximal)
        # compute rarity for all maximum size configurations
        for m in maximal:
            if not m:continue
            allpts=[((a,b,1),(c,d,1)) for (a,b),(c,d) in zip(X,Y)]+[cand[i] for i in m]
            hist={}
            for u,v in combinations(allpts,2):
                q=pair(u,v);hist[q]=hist.get(q,0)+1
            print(' max example',len(allpts),sorted(hist.values()),'rare',sum(c<=len(allpts) for c in hist.values()))
