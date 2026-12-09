"""Exact rational-curve grades for a moving site on a rigid centered three-color rim."""
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json,random,runpy,sys
home=Path(__file__).resolve().parent
low=runpy.run_path(str(home/'six-marked-sample.py'))
R=runpy.run_path(str(home/'one-relation-trial.py'))['R']
pairs=list(combinations(range(6),2));triples=list(combinations(range(6),3))

def six_colors(S,H,phi,p,ev):
    K=R(p);red=lambda f:f%phi
    P=[(ev(x),ev(y)) for x,y in S];old=list(map(ev,H));hue=set(old);bank=set();counts=Counter()
    def N(a):return red(a[0]*a[1])
    def dist(a,b):return K.mul(K.sub(a[0],b[0]),K.sub(a[1],b[1]))
    def accept(T):
        if T not in P and len(hue|{dist(T,A) for A in P})<=8:bank.add(T)
    def line(i,j,t):
        x,y=S[i];X,Y=S[j];return red(Y-y),red(X-x),red(X*Y-x*y+t)
    def guard(sp,den,q):
        forms=list(sp)+[(red(x-den*h),v) for x,v in sp for h in H]
        forms += [(red(x-y),red(v-w)) for (x,v),(y,w) in combinations(sp,2)]
        counts['comparisons']+=len(forms)
        for u,v in forms:
            a,b=ev(u),ev(v)
            if q is None:
                if not a and u:raise ArithmeticError('rational guard')
                continue
            q0,q1,q2,aa,bb,cc=q
            if not a and not b:
                if u or v:raise ArithmeticError('affine content')
            elif (aa*b*b-bb*a*b+cc*a*a)%p==0 and red(q0*v*v-q1*u*v+q2*u*u):
                raise ArithmeticError('affine resultant')
    for i,j in pairs:
        X,Y=S[i]
        for h,g in product(H,repeat=2):
            A,B,C=line(i,j,h-g)
            a,b,c=map(ev,(A,B,C))
            if not a or not b:raise ArithmeticError('quadratic frame')
            q0,q1,q2=red(X*(B*Y-C)-B*h),red(C-B*Y+A*X),red(-A)
            aa,bb,cc=map(ev,(q0,q1,q2))
            if (bb*bb-4*aa*cc)%p==0 and red(q1*q1-4*q0*q2):raise ArithmeticError('discriminant')
            sp=[(red((h+x*y-X*Y)*B+(X-x)*C),red((Y-y)*B-(X-x)*A)) for x,y in S]
            guard(sp,B,(q0,q1,q2,aa,bb,cc));counts['quadratic']+=1
            for z in K.roots(cc,bb,aa):accept((z,K.scale(K.sub(c,K.scale(z,a)),pow(b,-1,p))))
    for i,j,k in triples:
        A,B,C=line(i,j,0);U,V,W=line(i,k,0)
        D=red(A*V-B*U)
        if not D:continue
        iv=ev(D)
        if not iv:raise ArithmeticError('circumcenter frame')
        X,Y=red(C*V-B*W),red(A*W-C*U)
        sp=[(red((X-D*x)*(Y-D*y)),D*0) for x,y in S]
        guard(sp,red(D*D),None);counts['circumcenters']+=1
        accept((ev(X)*pow(iv,-1,p)%p,ev(Y)*pow(iv,-1,p)%p))
    B=sorted(bank)
    E=[[dist(a,b) for b in B[:i]] for i,a in enumerate(B)]
    spokes=[{dist(t,a) for a in P}-hue for t in B]
    cap=0;nodes=0
    def visit(tail,C,extra):
        nonlocal cap,nodes
        cap=max(cap,len(C));nodes+=1
        for pos,i in enumerate(tail):
            if len(C)+len(tail)-pos<=cap:break
            new=extra|spokes[i]|({E[i][j] for j in C}-hue)
            if len(new)<=2:
                ids=[j for j in tail[pos+1:] if len(new|spokes[j]|({E[j][i]}-hue))<=2]
                visit(ids,C+(i,),new)
    visit(list(range(len(B))),(),set())
    return dict(bank=len(B),cap=cap+6,nodes=nodes,guards=counts)

def run(index,name,S,phi,rng):
    H=[]
    for i,j in pairs:
        a,b=S[i];c,d=S[j];h=((a-c)*(b-d))%phi
        assert h
        if h not in H:H.append(h)
    if len(H)>=7:
        return low['project'](index,name,S,phi,1000081,rng)
    assert len(H)==6
    h=low['MODELS'][index]['torsion'];p=1000081
    root=next(y for y in (pow(g,(p-1)//h,p) for g in range(1,p)) if all(pow(y,j,p)!=1 for j in range(1,h)))
    for attempt in range(20):
        v=rng.randrange(2,p);ev=lambda f:int(f(1,v,root))%p
        hues=set(map(ev,H))
        if len(hues)!=6 or 0 in hues:continue
        try:q=six_colors(S,H,phi,p,ev)
        except ArithmeticError:continue
        return dict(model=index,chart=name,h=h,p=p,w=root,t=1,v=v,colors=6,outcome='graded',**q)
    raise ArithmeticError((index,name,'no good v'))
if __name__=='__main__':
    rng=random.Random(132603);data=[]
    for i,M in enumerate(low['MODELS'][:10]):
        for name,S,phi in low['charts'](dict(M,dimension=1)):
            data.append(run(i,name,S,phi,rng))
        group=[g for g in data if g['model']==i]
        print(i,Counter((x['colors'],x.get('cap',0)) for x in group),flush=True)
    Path(sys.argv[1]).write_text(json.dumps(data,separators=(',',':'))+'\n')
