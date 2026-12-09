"""Faithful five-site bank for six or seven named colors and at most two missing hues."""
import runpy,sys
from pathlib import Path
from itertools import combinations,product
from collections import Counter
home=Path(__file__).resolve().parent
low=runpy.run_path(str(home.parent/'center-four-rim'/'six-marked-sample.py'))
Klass=runpy.run_path(str(home.parent/'center-four-rim'/'one-relation-trial.py'))['R']
R=low['R'];zero=R.constant(0)
def grade(S,phi,p,ev):
    zero=S[0][0]-S[0][0]
    red=lambda a:a%phi
    K=Klass(p);P=[(ev(a),ev(b)) for a,b in S]
    pairs=list(combinations(range(5),2));old=[]
    for i,j in pairs:
        a,b=S[i];c,d=S[j];z=red((a-c)*(b-d))
        if z not in old:old.append(z)
    hue=set(map(ev,old));assert len(old) in (6,7,8)
    if len(hue)!=len(old) or 0 in hue:raise ArithmeticError('old')
    room=8-len(hue)
    bank=set();counts=Counter()
    def dist(a,b):return K.mul(K.sub(a[0],b[0]),K.sub(a[1],b[1]))
    def add_point(q):
        if q not in P and len({dist(q,a) for a in P}-hue)<=room:bank.add(q)
    def line(i,j,t=zero):
        (x,y),(X,Y)=S[i],S[j]
        return red(Y-y),red(X-x),red(X*Y-x*y+t)
    def guard(sp,D,q=None):
        forms=sp+[(red(a-D*h),b) for a,b in sp for h in old]
        forms += [(red(a-u),red(b-v)) for (a,b),(u,v) in combinations(sp,2)]
        counts['comparisons']+=len(forms)
        for u,v in forms:
            a,b=ev(u),ev(v)
            if q is None:
                if not a and u:raise ArithmeticError('rational')
                continue
            q0,q1,q2,aa,bb,cc=q
            if not a and not b:
                if u or v:raise ArithmeticError('coefficients')
            elif not (aa*b*b-bb*a*b+cc*a*a)%p and red(q0*v*v-q1*u*v+q2*u*u):
                raise ArithmeticError('resultant')
    def circle(i,h,line):
        X,Y=S[i];A,B,C=line;a,b,c=map(ev,line)
        if not a or not b:raise ArithmeticError('vertical')
        q0,q1,q2=red(X*(B*Y-C)-B*h),red(C-B*Y+A*X),red(-A)
        aa,bb,cc=map(ev,(q0,q1,q2))
        if not (bb*bb-4*aa*cc)%p and red(q1*q1-4*q0*q2):raise ArithmeticError('discriminant')
        sp=[(red((h+x*y-X*Y)*B+(X-x)*C),red((Y-y)*B-(X-x)*A)) for x,y in S]
        guard(sp,B,(q0,q1,q2,aa,bb,cc));counts['quadratic_templates']+=1
        for z in K.roots(cc,bb,aa):
            add_point((z,K.scale(K.sub(c,K.scale(z,a)),pow(b,-1,p))))
    for i,j in pairs:
        for h,g in product(old,repeat=2):circle(i,h,line(i,j,h-g))
        for k in range(5):
            if k not in (i,j):
                for h in old:circle(k,h,line(i,j))
    def meet(L,M):
        A,B,C=L;U,V,W=M
        D,X,Y=red(A*V-B*U),red(C*V-B*W),red(A*W-C*U)
        if not ev(D):
            if D:raise ArithmeticError('parallel sample')
            return
        sp=[(red((X-D*x)*(Y-D*y)),zero) for x,y in S]
        guard(sp,red(D*D));counts['rational_templates']+=1
        add_point((ev(X)*pow(ev(D),-1,p)%p,ev(Y)*pow(ev(D),-1,p)%p))
    for i,j,k in combinations(range(5),3):meet(line(i,j),line(i,k))
    B=sorted(bank)
    sp=[{dist(q,a) for a in P}-hue for q in B]
    edges=[[dist(a,b) for b in B[:i]] for i,a in enumerate(B)]
    cap=0;nodes=0
    def dfs(C,ids,H):
        nonlocal cap,nodes
        cap=max(cap,len(C));nodes+=1
        for j,i in enumerate(ids):
            if len(C)+len(ids)-j<=cap:break
            new=H|sp[i]|({edges[i][a] for a in C}-hue)
            if len(new)>room:continue
            tail=[k for k in ids[j+1:] if len(new|sp[k]|({edges[k][i]}-hue))<=room]
            dfs(C+(i,),tail,new)
    dfs((),list(range(len(B))),set())
    return dict(colors=len(hue),guards=counts,bank=len(B),nodes=nodes,order_bound=5+cap)
