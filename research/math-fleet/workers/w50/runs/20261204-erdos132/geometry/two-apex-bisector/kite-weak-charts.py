"""Three-parameter kite charts: 22 weak observers and four one-relation freely moving observers."""
from itertools import combinations,product
from collections import Counter
from random import Random
from pathlib import Path
import json,sys
from flint import fmpz_mpoly_ctx,nmod_poly
R=fmpz_mpoly_ctx.get(('a','b','v','w'));a,b,v,w=R.gens();zero=R.constant(0);one=R.constant(1)
def frames():
    def pins(A,B,D):
        return [(zero,zero),(2*D,2*D),(D+A,D-A),(D+B,D-B)]
    S=pins(a,b,one);rep={}
    for i,j in combinations(range(4),2):
        x,y=S[i];u,z=S[j];e,f=x-u,y-z;rep.setdefault(str(e*f),(e,f))
    assert len(rep)==4
    for i,(x,y) in enumerate(S):
        for h,(e,f) in enumerate(rep.values()):
            yield f'four-circle-{i}-{h}',[(v*A,v*B) for A,B in S]+[(v*x+e*v*v,v*y+f)],w-1,1
    for i,j in combinations(range(4),2):
        (x,y),(X,Y)=S[i],S[j];A=Y-y;B=X-x;C=X*Y-x*y
        yield f'four-axis-{i}-{j}',[(B*u,B*z) for u,z in S]+[(B*v,C-A*v)],w-1,1
    p=1000081
    for name,A,B,D,phi,poly in [('radius',w,a,one,w*w+3,[3,0,1]),('step',a,a+2*w,one,w*w+1,[1,0,1]),
        ('opposite',a,-a,one,w-1,[-1,1]),('side',a*a+1,2*a*a,2*a,w-1,[-1,1])]:
        root=min(int(r) for r,e in nmod_poly(poly,p).roots())
        yield 'three-'+name,pins(A,B,D)+[(b,v)],phi,root

def grade(name,S,phi,root,p,rng):
    pairs=list(combinations(range(5),2));tris=list(combinations(range(5),3))
    def det(P,Q,U):return (Q[0]-P[0])*(U[1]-P[1])-(Q[1]-P[1])*(U[0]-P[0])
    actual=[]
    for i,j in pairs:
        h=((S[i][0]-S[j][0])*(S[i][1]-S[j][1]))%phi
        if h not in actual:actual.append(h)
    assert len(actual)==7
    for attempt in range(20):
        av,bv,vv=[rng.randrange(2,p) for _ in range(3)];ev=lambda f:int(f(av,bv,vv,root))%p
        P=[(ev(x),ev(y)) for x,y in S];H=set(map(ev,actual))
        if 0 in H or len(H)!=7:continue
        col=[(i,j,k) for i,j,k in tris if not det(P[i],P[j],P[k])%p]
        if any(det(S[i],S[j],S[k])%phi for i,j,k in col):continue
        if any(all(z in col for z in combinations(q,3)) for q in combinations(range(5),4)):raise ValueError('four collinear')
        def dist(A,B):return (A[0]-B[0])*(A[1]-B[1])%p
        bank=set();bad=False
        def add(q):
            if q not in P and len(H|{dist(q,A) for A in P})<=8:bank.add(q)
        def line(i,j):
            x,y=P[i];X,Y=P[j];return (Y-y)%p,(X-x)%p,(X*Y-x*y)%p
        def solver(i,j,k,l):
            A,B,C=line(i,j);U,V,W=line(k,l);D=(A*V-B*U)%p
            if not D:return None
            inv=pow(D,-1,p)
            return lambda a,b:(((C+a)*V-(W+b)*B)*inv%p,(A*(W+b)-U*(C+a))*inv%p)
        for i,j,k in tris:
            solve=solver(i,j,i,k)
            if solve is None:
                l,m=[z for z in range(5) if z not in (i,j,k)]
                solve=solver(i,j,l,m)
                if solve is None:bad=True;break
                for u,z in product(H,repeat=2):add(solve(u-z,0))
            else:
                add(solve(0,0))
                for u,z,f in product(H,repeat=3):add(solve(u-z,u-f))
        if bad:continue
        B=sorted(bank)
        edges=[[dist(x,y) for y in B[:i]] for i,x in enumerate(B)]
        spokes=[{dist(x,a) for a in P}-H for x in B];cap=0;nodes=0
        def visit(C,tail,extra):
            nonlocal cap,nodes
            cap=max(cap,len(C));nodes+=1
            for n,i in enumerate(tail):
                if len(C)+len(tail)-n<=cap:break
                new=extra|spokes[i]|({edges[i][j] for j in C}-H)
                if len(new)>1:continue
                rest=[q for q in tail[n+1:] if len(new|spokes[q]|({edges[q][i]}-H))<=1]
                visit(C+(i,),rest,new)
        visit((),list(range(len(B))),set())
        return dict(chart=name,p=p,a=av,b=bv,v=vv,w=root,collinear=col,bank=len(B),nodes=nodes,order_bound=5+cap)
    raise ValueError(('no good chart',name))
if __name__=='__main__':
    rng=Random(132422);rows=[grade(name,S,phi,root,1000081,rng) for name,S,phi,root in frames()]
    Path(sys.argv[1]).write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print(len(rows),Counter(r['order_bound'] for r in rows))
