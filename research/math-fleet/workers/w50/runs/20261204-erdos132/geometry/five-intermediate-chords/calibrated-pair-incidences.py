"""Line and quadratic coordinates for every calibrated seed with three fresh spokes.

All polynomials use the same rational stereographic phase as three-old-spokes.py.
A template records the affine line, its norm constraint, and its three named
fresh spokes as affine functions of one signed coordinate.
"""
from itertools import combinations,product,permutations
from functools import lru_cache
from pathlib import Path
import argparse,json,runpy
from flint import fmpz_poly
core=runpy.run_path(str(Path(__file__).with_name("three-old-spokes.py")))
boundary=runpy.run_path(str(Path(__file__).with_name("triangle-real-boundary.py")))
ONE=fmpz_poly([1])


@lru_cache(maxsize=None)
def geometry_model(model):
    if isinstance(model,int):
        five=runpy.run_path(str(Path(__file__).with_name("five-chord-models.py")))
        return five['geometry'](model)[:5]
    return core["geometry"](model)


@lru_cache(maxsize=None)
def templates(model):
    pins,D,old,k,norm=geometry_model(model)
    def make(i,h,j,l,rhs,fresh,tag):
        # The line is lx*x+ly*y=rhs. Its signed coordinate is lx*y-ly*x.
        lx,ly=2*(pins[l][0]-pins[j][0]),2*k*(pins[l][1]-pins[j][1])
        L=lx*lx+ly*ly
        X=(rhs*lx,-ly);Y=(rhs*ly,lx)
        a,b=X[0]-L*pins[i][0],Y[0]-L*pins[i][1]
        Q=(norm(a,b)-old[h]*L*L,2*(a*X[1]+k*b*Y[1]),norm(X[1],Y[1]))
        hues=[]
        for t in fresh:
            dx,dy=2*(pins[i][0]-pins[t][0]),2*k*(pins[i][1]-pins[t][1])
            hues.append((old[h]*L+dx*X[0]+dy*Y[0],dx*X[1]+dy*Y[1]))
        return dict(tag=tag,L=L,X=X,Y=Y,Q=Q,hues=hues)
    ans=[]
    for i,j in combinations(range(5),2):
        for h,b in product(range(len(old)),repeat=2):
            ans.append(make(i,h,i,j,old[h]-old[b],[t for t in range(5) if t not in (i,j)],["two",i,h,j,b]))
    for i in range(5):
        for h in range(len(old)):
            for j,l in combinations((t for t in range(5) if t!=i),2):
                ans.append(make(i,h,j,l,0*D,[t for t in range(5) if t not in (i,l)],["axis",i,h,j,l]))
    assert len(ans)==10*len(old)**2+30*len(old)
    return ans


def pair_polynomial(S,T,match,old):
    (i,j),(l,m)=match
    def line(a,b):
        c,e=S["hues"][a]; C,E=T["hues"][b]
        return e*T["L"],-E*S["L"],C*S["L"]-c*T["L"]
    a,b,c=line(i,l);d,e,f=line(j,m)
    H=a*e-b*d; R=c*e-b*f; V=a*f-c*d
    def norm(Q,u,h):
        return Q[0]*h*h+Q[1]*u*h+Q[2]*u*u
    def same(c,d): return c-d
    if H:
        n=norm(S["Q"],R,H);m=norm(T["Q"],V,H)
        if n or m:
            return n.gcd(m),False
        X=S["X"][0]*H+S["X"][1]*R
        Y=S["Y"][0]*H+S["Y"][1]*R
        U=T["X"][0]*H+T["X"][1]*V
        W=T["Y"][0]*H+T["Y"][1]*V
        if X*T["L"]==U*S["L"] and Y*T["L"]==W*S["L"]:
            return H,False
        for site,r in ((S,R),(T,V)):
            hues=[p*H+q*r for p,q in site["hues"]]
            scale=site["L"]*H
            if any(h==o*scale for h in hues for o in old) or any(x==y for x,y in combinations(hues,2)):
                return H,False
        return None,True
    if R or V:
        return R.gcd(V),False
    if not b:
        a,b,c=d,e,f
    assert b
    C,B,A=S["Q"]
    z,y,x=T["Q"]
    D=x*a*a; E=-y*a*b-2*x*a*c; F=z*b*b+y*c*b+x*c*c
    resultant=(A*F-C*D)**2-(A*E-B*D)*(B*F-C*E)
    return (resultant,False) if resultant else (None,True)


@lru_cache(maxsize=None)
def excluded_phase(model):
    pins,D,old,k,norm=geometry_model(model)
    h=D
    for d in old: h*=d
    for a,b in combinations(old,2): h*=a-b
    return h//h.gcd(h.derivative())


def grade(model,seed,first,end):
    bank=templates(model)
    _,_,old,_,_=core["geometry"](model)
    forbidden=excluded_phase(model)
    pairs=list(product(combinations(range(3),2),permutations(range(3),2)))
    out=[]
    for i in range(first,end):
        wild=[]; finite={}
        for j,match in enumerate(pairs):
            q,always=pair_polynomial(bank[seed],bank[i],match,old)
            if always:
                wild.append(j); continue
            q=q//q.gcd(q.derivative())
            q=q//q.gcd(forbidden)
            for t,_ in q.factor()[1]:
                coeff=tuple(map(int,t))
                if boundary["has_real_root"](coeff):
                    finite.setdefault(coeff,[]).append(j)
        if wild or finite:
            out.append({"other":i,"wild":wild,"phases":[[p,v] for p,v in sorted(finite.items())]})
    return dict(model=model,seed=seed,first=first,end=end,matchings=len(pairs),results=out)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('model',choices=['triangle','ap'])
    p.add_argument('seed',type=int);p.add_argument('first',type=int);p.add_argument('end',type=int)
    a=p.parse_args()
    print(json.dumps(grade(a.model,a.seed,a.first,a.end),separators=(',',':')))
