"""Three-color moving kites: full off-line marker and one missing hue.

Only points with three named spokes to the original four pins are needed
to find the fiber. Others use at least two missing spokes, hence have total
capacity eight under the four-concyclic bound.
"""
import sys,json,runpy
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
from random import Random
from flint import fmpz_mpoly_ctx,nmod_poly
home=Path(__file__).resolve().parent
R=runpy.run_path(str(home.parent/'center-four-rim'/'one-relation-trial.py'))['R']
ctx=fmpz_mpoly_ctx.get(('t','x','w'));t,x,w=ctx.gens();Z=ctx.constant(0);I=ctx.constant(1)
def full_grade(P,H,K):
    p=K.p
    def inv(z):
        a,b=z%p,z//p;c=pow((a*a-K.delta*b*b)%p,-1,p)
        return K.make(a*c,-b*c)
    def dist(a,b):return K.mul(K.sub(a[0],b[0]),K.sub(a[1],b[1]))
    def line(i,j):
        a,b=P[i];c,d=P[j]
        return K.sub(d,b),K.sub(c,a),K.sub(K.mul(c,d),K.mul(a,b))
    bank=set()
    def accept(T):
        if T not in P and len(H|{dist(T,U) for U in P})<=8:bank.add(T)
    for i,j,k in combinations(range(5),3):
        a,b,c=line(i,j);d,e,f=line(i,k);iv=inv(K.sub(K.mul(a,e),K.mul(b,d)))
        def solve(u,v):
            F=K.add(c,u);G=K.add(f,v)
            return (K.mul(iv,K.sub(K.mul(e,F),K.mul(b,G))),K.mul(iv,K.sub(K.mul(a,G),K.mul(d,F))))
        accept(solve(0,0))
        for u,v,s in product(H,repeat=3):accept(solve(K.sub(u,v),K.sub(u,s)))
    B=sorted(bank);sp=[{dist(U,A) for A in P}-H for U in B]
    E=[[dist(a,b) for b in B[:i]] for i,a in enumerate(B)]
    best=0;nodes=0
    def dfs(C,ids,h):
        nonlocal best,nodes
        best=max(best,len(C));nodes+=1
        for j,i in enumerate(ids):
            if len(C)+len(ids)-j<=best:break
            new=h|sp[i]|({E[i][k] for k in C}-H)
            if len(new)<=1:
                tail=[s for s in ids[j+1:] if len(new|sp[s]|({E[s][i]}-H))<=1]
                dfs(C+(i,),tail,new)
    dfs((),list(range(len(B))),set())
    return dict(bank=len(B),nodes=nodes,bound=5+best)

def model(name):
    return dict(radius=(w,t,I,w*w+3,[3,0,1]),step=(t,t+2*w,I,w*w+1,[1,0,1]),
        opposite=(t,-t,I,w-1,[-1,1]),side=(t*t+1,2*t*t,2*t,w-1,[-1,1]))[name]
def grade(name,p,phase,xi,frame=None):
    if frame is None:
        aa,bb,D,phi,poly=model(name)
        w0=min(int(r) for r,e in nmod_poly(poly,p).roots())
        red=lambda f:f%phi
        S=[(Z,Z),(2*D,2*D),(red(D+aa),red(D-aa)),(red(D+bb),red(D-bb))]
        return grade_frame(name,p,phase,xi,w0,S,phi,x,lambda f:int(f(phase,xi,w0))%p)
    S,phi,X,w0=frame
    return grade_frame(name,p,phase,xi,w0,S,phi,X,lambda f:int(f(w0,phase,xi))%p)

def grade_frame(name,p,phase,xi,w0,S,phi,x,ev):
    Z=x-x
    I=Z+1
    red=lambda f:f%phi
    C=lambda a:(a,Z,Z);Y=(Z,I,Z)
    def add(a,b):return tuple(red(u+v) for u,v in zip(a,b))
    def sub(a,b):return tuple(red(u-v) for u,v in zip(a,b))
    def scale(a,f):return tuple(red(a*v) for v in f)
    def mul(a,b):return tuple(red(sum((a[j]*b[i-j] for j in range(i+1)),Z)) for i in range(3))
    def ds(a,b):return mul(sub(a[0],b[0]),sub(a[1],b[1]))
    P=[(C(u),C(v)) for u,v in S]+[(C(x),Y)]
    pairs=list(combinations(range(4),2))
    H=[]
    for i,j in pairs:
        h=ds(P[i],P[j])
        if h not in H:H.append(h)
    assert len(H)==3
    H+= [ds(P[4],A) for A in P[:4]]
    guard=H+[sub(a,b) for a,b in combinations(H,2)]
    for i,j in pairs:
        (a,b),(c,d)=S[i],S[j]
        guard.append(sub(scale(c-a,sub(Y,C(b))),scale(d-b,sub(C(x),C(a)))))
    assert all(any(g) and not g[2] for g in guard)
    mod=lambda h:tuple(map(ev,h))
    gm=list(map(mod,guard));hm=list(map(mod,H))
    if any(not(a or b) for a,b,c in gm):raise ArithmeticError('guard content')
    K=R(p);val=lambda u,z:K.add(u[0],K.mul(z,K.add(u[1],K.scale(z,u[2]))))
    def applies(q,z):
        for g,gr in zip(guard,gm):
            if val(gr,z):continue
            a,b,_=g
            if not gr[1]:raise ArithmeticError('guard root')
            f0,f1,f2=q
            test=f0*b*b-f1*a*b+f2*a*a if f2 else f0*b-f1*a
            if red(test):raise ArithmeticError('exceptional resultant')
            if f2 and not (ev(f1)**2-4*ev(f0)*ev(f2))%p and red(f1*f1-4*f0*f2):
                raise ArithmeticError('exceptional discriminant')
            return False
        return True
    extra=defaultdict(set);counts=Counter();univ=[]
    Smod=[(ev(a),ev(b)) for a,b in S]
    for i,j,k in combinations(range(4),3):
        a,b=S[i];c,d=S[j];e,f=S[k]
        A,B,U,V=red(d-b),red(c-a),red(f-b),red(e-a)
        det=red(A*V-B*U)
        if not ev(det):raise ArithmeticError('reference determinant')
        iv=pow(ev(det),-1,p);dsq=red(det*det)
        Q=[(scale(det,x),scale(det,y)) for x,y in P];h2=[scale(dsq,h) for h in H]
        ell=next(m for m in range(4) if m not in (i,j,k))
        for u,v,s in product(range(7),repeat=3):
            F=add(sub(H[u],H[v]),C(red(c*d-a*b)));G=add(sub(H[u],H[s]),C(red(e*f-a*b)))
            T=(sub(scale(V,F),scale(B,G)),sub(scale(A,G),scale(U,F)))
            if any(T==q for q in Q):continue
            norm=sub(ds(T,Q[i]),h2[u])
            a1,a2=ds(T,Q[ell]),ds(T,Q[4])
            test=[sub(a1,g) for g in h2]+[sub(a2,g) for g in h2]+[sub(a1,a2)]
            if not any(norm) and not all(any(q) for q in test):
                if not any(all(scale(den,co)==scale(det,ref) for co,ref in zip(T,U0)) for den,U0 in univ):
                    univ.append((det,T))
                continue
            carrier=[norm] if any(norm) else test
            nmod=mod(norm);tmod=list(map(mod,test));tx,ty=map(mod,T)
            for q in carrier:
                deg=next(d for d in (2,1,0) if q[d]);c0,c1,c2=mod(q)
                if not [c0,c1,c2][deg]:raise ArithmeticError('carrier degree')
                counts[deg]+=1
                roots=K.roots(c2,c1,c0) if deg==2 else ([-c0*pow(c1,-1,p)%p] if deg else [])
                for z in roots:
                    if not applies(q,z):continue
                    if val(nmod,z) or all(val(test,z) for test in tmod):continue
                    loc=K.scale(val(tx,z),iv),K.scale(val(ty,z),iv)
                    if loc not in Smod and loc!=(xi,z):extra[z].add(loc)
    max_no_carrier=5+len(univ)+8
    if max_no_carrier>=17:raise ValueError(('universal strong family too large',name,len(univ)))
    terminal=[]
    for z,pts in extra.items():
        if 5+len(univ)+len(pts)+8<17:continue
        Pz=Smod+[(xi,z)]
        h=set(val(g,z) for g in hm);assert len(h)==7 and 0 not in h
        terminal.append(dict(y=z,**full_grade(Pz,h,K)))
    return dict(model=name,p=p,phase=phase,split_x=xi,cyclotomic=w0,universal=len(univ),
        carrier_degrees=counts,strong_fibers=len(extra),max_extra_strong=max(map(len,extra.values()),default=0),
        strong_histogram=Counter(map(len,extra.values())),terminal=terminal,
        order_bound=max([max_no_carrier]+[5+len(univ)+len(v)+8 for v in extra.values() if 5+len(univ)+len(v)+8<17]+[q['bound'] for q in terminal]))
if __name__=='__main__':
    rng=Random(132434);out=[]
    for name in ('radius','step','opposite','side'):
        for attempt in range(10):
            a,b=rng.randrange(2,1000081),rng.randrange(2,1000081)
            try:r=grade(name,1000081,a,b);break
            except ArithmeticError:continue
        else:raise ArithmeticError(('no good fiber',name))
        out.append(r);print(name,r['order_bound'],len(r['terminal']),flush=True)
        Path(sys.argv[1]).write_text(json.dumps(out,separators=(',',':'))+'\n')
