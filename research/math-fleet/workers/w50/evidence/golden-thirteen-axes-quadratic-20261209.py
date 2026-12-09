from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from collections import Counter
import json
Z=(F(0),F(0)); ONE=(F(1),F(0))
def k(a,b=0):return (F(a),F(b))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[0],x[1]-y[1])
def mul(x,y):return (x[0]*y[0]+5*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def scale(x,c):return (x[0]*c,x[1]*c)
def div(x,y):return scale(mul(x,(y[0],-y[1])),1/(y[0]**2-5*y[1]**2))
def sq(x):return mul(x,x)
def positive(x,e):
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
    V=[(g(1,i),g(2,i)) for i in range(n)]
    def B(x,y):return add(sub(mul(J,mul(x[0],y[0])),mul(H,add(mul(x[0],y[1]),mul(x[1],y[0])))),mul(G,mul(x[1],y[1])))
    def Q(x):return B(x,x)
    def dist(x,y):return div(Q(vs(x,y)),den)
    assert all(dist(V[i],V[j])==D[i][j] for i,j in product(range(n),repeat=2))
    Fv=list(map(Q,V));raw=[];axes={}
    for i,j in combinations(range(n),2):
        u=vs(V[j],V[i]);L=(scale(sub(mul(J,u[0]),mul(H,u[1])),2),scale(sub(mul(G,u[1]),mul(H,u[0])),2));R=sub(Fv[j],Fv[i]);p=L[0] if L[0]!=Z else L[1];key=tuple(div(x,p) for x in (*L,R));raw.append((i,j,L,R));axes.setdefault(key,[]).append((i,j))
    for pairs in axes.values():assert len({i for pair in pairs for i in pair})==2*len(pairs)
    max_axis=max(map(len,axes.values()));cap=min(9,10-max_axis);cand={};nf=Counter();nflines=0;lines=0;reallines=0;intersections=0;parallels=0;classes=[];radicals={}
    def record(x):
        v=[dist(x,y) for y in V];f=set(v)-old
        if Z not in v and len(f)<=cap:cand[x]=f
    def linecircle(center,radius,L,R):
        nonlocal lines,reallines,nflines
        lines+=1
        if L[1]!=Z:W=(Z,div(R,L[1]));U=(ONE,div(scale(L[0],-1),L[1]))
        else:W=(div(R,L[0]),Z);U=(Z,ONE)
        h=Q(U);W=va(W,vm(U,div(scale(B(vs(W,center),U),-1),h)))
        T=div(sub(mul(den,radius),Q(vs(W,center))),h)
        if T!=Z and not any(positive(T,e) for e in (1,-1)):return
        reallines+=1;t=root(T)
        if t is not None:record(va(W,vm(U,t)));record(vs(W,vm(U,t)));return
        nflines+=1
        vals=[(div(add(Q(vs(W,v)),mul(T,h)),den),div(scale(B(vs(W,v),U),2),den)) for v in V]
        f={q for q in vals if q[1]!=Z or q[0] not in old}
        if (Z,Z) not in vals and len(f)<=cap:
            nf[len(f)]+=1
            if T not in radicals:
                for i,(R,_) in enumerate(classes):
                    t=root(div(T,R))
                    if t is not None:radicals[T]=(i,t);break
                else:
                    radicals[T]=(len(classes),ONE);classes.append((T,{}))
            i,t=radicals[T];R,points=classes[i];u=vm(U,t)
            for sign in (1,-1):
                v=vm(u,k(sign));x=(W,v)
                points[x]=frozenset((A,mul(B1,mul(t,k(sign)))) for A,B1 in f)
    for i,j,L,R in raw:
        for r,t in product(P,repeat=2):linecircle(V[i],r,L,sub(R,mul(den,sub(t,r))))
        for v,r in product(V,P):linecircle(v,r,L,R)
    for (A,B1,R),(C,D1,S) in combinations(axes,2):
        E=sub(mul(A,D1),mul(B1,C))
        if E==Z:parallels+=1;continue
        intersections+=1;record((div(sub(mul(R,D1),mul(B1,S)),E),div(sub(mul(A,S),mul(R,C)),E)))
    hist=Counter(map(len,cand.values()))
    result=dict(name=name,axes=len(axes),axis_hist=dict(Counter(map(len,axes.values()))),max_axis=max_axis,axes_max=[v for v in axes.values() if len(v)==max_axis],complete_candidate_cap=cap,lines=lines,real_lines=reallines,nonsquare_lines=nflines,nonsquare_survivor_assignments=dict(nf),independent_bisector_intersections=intersections,parallel_distinct_bisectors=parallels,field_candidates=dict(hist))
    print(json.dumps(result),flush=True)
    # Every possible point at this cap lies in K if nonsquare survivors are absent.
    # Only run the subset census at caps with complete K coverage.
    for limit in range(6,cap+1):
        C=sorted(x for x,f in cand.items() if len(f)<=limit);allv=V+C
        edge={(i,j):dist(allv[i],allv[j]) for i,j in combinations(range(len(allv)),2)}
        links={(i,j):edge[n+i,n+j] for i,j in combinations(range(len(C)),2)}
        sizes=Counter();minrare=n*(n-1)//2;maxsize=n;best=None
        def visit(chosen,available,labels):
            nonlocal minrare,maxsize,best
            size=n+len(chosen);sizes[len(chosen)]+=1;counts=Counter(edge[p,q] for p,q in combinations(list(range(n))+[n+i for i in chosen],2));minrare=min(minrare,sum(c<=size for c in counts.values()))
            if size>maxsize:maxsize=size;best={'indices':chosen,'histogram':sorted(counts.values()),'coords':[[[str(f) for f in q] for q in C[i]] for i in chosen]}
            for ix,j in enumerate(available):
                new=labels|cand[C[j]]|({links[i,j] for i in chosen}-old)
                if len(new)<=limit:
                    future=[h for h in available[ix+1:] if len(new|cand[C[h]]|({links[i,h] for i in chosen+[j]}-old))<=limit]
                    visit(chosen+[j],future,new)
        visit([],list(range(len(C))),set());print(json.dumps(dict(name=name,cap=limit,scope='K-only',sites=maxsize,subsets=dict(sizes),minrare=minrare,witness=best)),flush=True)
    # Every nonfield point at cap six has exactly six fresh labels. Its
    # palette fixes the global palette. All other points lie in its quadratic
    # field by subtracting squared-distance equations at noncollinear anchors.
    assert cap==6 and set(nf)<={6}
    assert all(len(f)==6 and any(B1!=Z for A,B1 in f) for R,points in classes for f in points.values())
    print(json.dumps(dict(name=name,quadratic_classes=len(classes),quadratic_points=sum(len(p) for R,p in classes),class_sizes=dict(Counter(len(p) for R,p in classes)),embedding_class_counts={str(e):sum(positive(R,e) for R,p in classes) for e in (1,-1)})),flush=True)
    stats={e:dict(groups=0,sizes=Counter(),minrare=100,maxsize=0,maxwitness=None) for e in (1,-1)}
    group_hist=Counter();max_pool=0
    OLD=frozenset((a,Z) for a in old);zero=(Z,Z)
    def emb(v):return (v,(Z,Z))
    def dist_ext(x,y,R):
        w=vs(x[0],y[0]);u=vs(x[1],y[1]);return (div(add(Q(w),mul(R,Q(u))),den),div(scale(B(w,u),2),den))
    for R,points in classes:
        groups={}
        for x,f in points.items():
            # Recompute the complete spoke palette from the transformed coordinates.
            vals=[dist_ext(x,emb(v),R) for v in V]
            assert zero not in vals and frozenset(vals)-OLD==f
            groups.setdefault(f,[]).append(x)
        for f,NF in groups.items():
            group_hist[len(NF)]+=1;K=[emb(x) for x,h in cand.items() if frozenset((v,Z) for v in h)<=f]
            pool=NF+K;max_pool=max(max_pool,len(pool));base=list(map(emb,V));palette=OLD|f;edges={};allv=base+pool
            for i,j in combinations(range(len(allv)),2):edges[i,j]=dist_ext(allv[i],allv[j],R)
            links={(i,j) for i,j in combinations(range(len(pool)),2) if edges[n+i,n+j] in palette}
            es=[e for e in (1,-1) if positive(R,e)]
            for e in es:stats[e]['groups']+=1
            def visit(chosen,avail):
                if chosen and chosen[0]<len(NF):
                    size=n+len(chosen);counts=Counter(edges[i,j] for i,j in combinations(list(range(n))+[n+i for i in chosen],2));rare=sum(v<=size for v in counts.values())
                    assert set(counts)<=palette and sum(counts.values())==size*(size-1)//2
                    for e in es:
                        st=stats[e];st['sizes'][len(chosen)]+=1;st['minrare']=min(st['minrare'],rare)
                        if size>st['maxsize']:
                            st['maxsize']=size;st['maxwitness']={'radicand':list(map(str,R)),'points':[[[[str(t) for t in a] for a in v] for v in pool[i]] for i in chosen],'histogram':sorted(counts.values())}
                for ix,j in enumerate(avail):
                    if not chosen and j>=len(NF):break
                    visit(chosen+[j],[h for h in avail[ix+1:] if (j,h) in links])
            visit([],list(range(len(pool))))
    print(json.dumps(dict(name=name,nonfield_group_hist=dict(group_hist),max_pool=max_pool,nonfield_stats=stats)),flush=True)
for c in CASES:run(*c)
