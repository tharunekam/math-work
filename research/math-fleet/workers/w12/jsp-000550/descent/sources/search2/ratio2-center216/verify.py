"""Recompute joint finite images as quotient lattices and original scale residues."""
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

ROOT = Path(__file__).resolve().parents[2]
NEW = ROOT/'root/three-lift'
OLD = ROOT/'root/root7-orientation'
def load(p): return json.loads(p.read_text())
def prod(x): return list(itertools.product(*x))
def f(x): return x*(x*x-1)*(x*x-4)
def D(t): return 9*t**6+32*t**5-100*t**3+32*t+36
def table(data,n,vectors):
    card,co,orders,relations,gens,points=data
    assert card == co*math.prod(orders)
    assert math.gcd(co,n)==1
    def digits(k):
        out=[]
        for d in orders: k,r=divmod(k,d);out.append(r)
        assert k==0
        return sp.Matrix(out)
    d=len(orders)
    if not d:
        return {v:0 for v in vectors},{(t,z):0 for t,z,_ in points}
    relmat=sp.diag(*orders)-sp.Matrix.hstack(*map(digits,relations))
    assert abs(relmat.det())==math.prod(orders)
    H=hermite_normal_form(relmat.row_join(n*sp.eye(d)))
    M=H.inv(); G=M*sp.Matrix.hstack(*map(digits,gens))
    def frac(vec):return tuple(z%1 for z in vec)
    return ({v:frac(G*sp.Matrix(v))for v in vectors},
            {(t,z):frac(M*digits(k))for t,z,k in points})
def center(p):
    fib={}
    for y in range(p):fib.setdefault(f(y)%p,[]).append(y)
    s={(p,3),(p,p-3),(2,(-30)%p)}
    for x in range(1,p):
        for y in fib.get(2*f(x)%p,[]):
            t=y*pow(x,-1,p)%p
            s.add((t,(2*(t**5-2)*x*x-5*(t**3-2))%p))
    return s
def normalized_2(a,b,m):
    v=(b-123*a)/2
    return (int(a)%m,int(v)%m) if a.denominator==v.denominator==1 else None
def main():
    V=[tuple(a+b for a,b in zip((2,0,1,6),v)) for v in prod([(0,8)]*4)]
    W=[tuple(a+b for a,b in zip((2,0,1,7),v)) for v in prod([(0,9,18)]*4)]
    assert set(V)==set(map(tuple,load(OLD/'prime829.json')['survivors']))
    fine=load(NEW/'cert216.json'); old=load(OLD/'cert72.json')
    live=set(itertools.product(V,W)); sizes=[]; place_keepers={}
    for source,mod in ((fine,27),(old,9)):
        for r in source['tables']:
            p=r['prime']
            initial=center(p); signed=set(map(tuple,r.get('signed',r['joined'])))
            both=initial&signed
            assert both==set(map(tuple,r['joined']))
            a,k=table(r['jacobian2'],16,V);b,h=table(r['jacobian3'],mod,W)
            possible={(k[pt],h[pt])for pt in both}
            if mod==27:
                live={(v,w)for v,w in live if (a[v],b[w]) in possible}
                sizes.append(len(live))
            allowed={pt for pt in both if k[pt] in set(a.values()) and h[pt]==b[(2,0,1,25)]}
            place_keepers[p]=place_keepers.get(p,allowed)&allowed
    assert sizes==[432,144,96,32]
    low={(t,z)for t,z,*_ in load(NEW/'targets.json')}
    Q=3**9;xsq={x*x%Q for x in range(Q)}
    disks=set()
    for t0,z0 in low:
        for t in range(t0,Q,243):
            A,B,C=(t**5-2)%Q,(-5*(t**3-2))%Q,(4*(t-2))%Q
            for q in xsq:
                if ((A*q+B)*q+C)%Q==0:
                    z=(2*A*q+B)%Q
                    if z%243==z0:disks.add((t%729,z%729))
    logs=load(NEW/'ternlog.json');assert disks==set(map(tuple,logs['disks']))
    def v3(n):
        if n==0:return 1000
        r=0
        while n%3==0:n//=3;r+=1
        return r
    assert all(min(v3(z),v3(54*t**5+160*t**4-300*t**2+32))<=2 for t,z in disks)
    def log(w):return tuple(sum(a*b[j] for a,b in zip(w,logs['generators']))//3%27 for j in (0,1))
    logpts={tuple(pt):tuple(x//3%27 for x in l)for pt,l in logs['logs']if all(x%3==0 for x in l)}
    live={(v,w)for v,w in live if log(w) in logpts.values()}
    assert len(live)==16 and {w for _,w in live}=={(2,0,1,25)}
    d3={pt for pt,val in logpts.items() if val==log((2,0,1,25))}
    prev=load(ROOT/'general/ratio2/twist7-certificate/final.json')
    gg=[[F(a),F(b)]for a,b in prev['generator_logs']]
    v2=(2,0,1,6);lg=normalized_2(*(sum(k*b[j] for k,b in zip(v2,gg))for j in [0,1]),8)
    good={(chart,t,z)for chart,t,z,values in prev['dyadic_disks']if 13975888 in values}
    d2={(t,z)for chart,t,z,a,b in prev['point_logs']if (chart,t,z)in good and normalized_2(2*F(a),F(b),8)==lg}
    assert len(d2)==8 and len(d3)==3
    mod=1; ms=[]
    for signed,work,ordinary in ((d2,256,32),(d3,729,81)):
        got=set()
        for t,z in signed:
            for x in range(work):
                y=t*x%work
                if ((t**5-2)*x**4-5*(t**3-2)*x*x+4*(t-2))%work or (2*(t**5-2)*x*x-5*(t**3-2)-z)%work:continue
                got.add((x%ordinary,y%ordinary))
            assert (7*t-8)%(ordinary if ordinary==32 else 243)==0
        assert got=={(7,8),(ordinary-7,ordinary-8)};mod*=ordinary
    for p,pts in sorted(place_keepers.items()):
        xstar=8*pow(7,-1,p)%p;zstar=-822*pow(343,-1,p)%p
        assert (xstar,zstar)in pts
        if len(pts)!=1:continue
        assert xstar**5%p!=2 and xstar!=2
        a=(2*(xstar**5-2))%p;assert ((zstar+5*(xstar**3-2))*pow(a,-1,p))%p==49%p
        mod*=p;ms.append(p)
    assert ms==[37,53,211,823,1223] and 3*mod==3238490244439584
    return dict(good_counts=sizes,signed_3adic_centers_mod729=sorted(d3),signed_2adic_disks=len(d2),jacobian_mod216=[2,0,1,214],ordinary_singletons=ms,center_square_modulus=mod,linear_modulus=3*mod)
if __name__=='__main__':print(json.dumps(main(),indent=2))
