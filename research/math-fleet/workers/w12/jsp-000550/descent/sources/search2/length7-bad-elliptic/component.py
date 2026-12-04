"""Elliptic and component-group reductions of all sixteen length-seven grid sections."""
from itertools import product
from math import gcd
from pathlib import Path
import json
import sympy as s
here=Path(__file__).resolve().parent
data=json.loads((here.parent/'length7-pencil/grid.json').read_text())
basis=data['quotient']['explicit_integral_basis']
ratios=json.loads((here.parents[1]/'c/length7-local/local.json').read_text())['rows']
crit=data['critical_values_polynomial']
u,v,h=s.symbols('u v h')
H=u**3-5*v*u**2+6*v**2*u-v**3-14*(u*u-3*v*u+v*v)*h+49*(u-v)*h*h-36*h**3
form=s.lambdify((u,v,h),H)
partials=[s.lambdify((u,v,h),H.diff(q))for q in (u,v,h)]
D=abs(int(s.discriminant(s.Poly.from_list(crit,gens=u))*crit[0]*crit[-1]))
def rank(rows,ell):
 if not rows:return 0
 return s.polys.matrices.DomainMatrix.from_Matrix(s.Matrix(rows)).convert_to(s.GF(ell)).rank()

def fiber(r,p,eps):
    def norm(a):
        a=[w%p for w in a];inv=pow(next(w for w in a if w),-1,p)
        return tuple(w*inv%p for w in a)
    pts=[(1,x,y)for x,y in product(range(p),repeat=2)if form(1,x,y)%p==0]
    pts +=[(0,1,y)for y in range(p)if form(0,1,y)%p==0]
    if form(0,0,1)%p==0:pts.append((0,0,1))
    qset=set(pts);O=pts[0]
    # Smoothness over the algebraic closure (all three projective charts).
    for var in (u,v,h):
        G=s.groebner([H.diff(q).subs(var,1)for q in (u,v,h)],*([z for z in (u,v,h)if z!=var]),modulus=p)
        assert list(G)==[1]
    def cross(X,Y):return tuple((X[(i+1)%3]*Y[(i+2)%3]-X[(i+2)%3]*Y[(i+1)%3])%p for i in range(3))
    def meet(X,Y):
        l=cross(X,Y) if X!=Y else tuple(f(*X)%p for f in partials)
        assert any(l)
        return {T for T in pts if sum(a*b for a,b in zip(l,T))%p==0}
    def star(X,Y):
        A=meet(X,Y)-{X,Y}
        if A:assert len(A)==1;return A.pop()
        if X==Y:return X
        assert X in meet(Y,Y) or Y in meet(X,X)
        return X if Y in meet(X,X) else Y
    eta=star(O,O)
    def plus(X,Y):return star(star(X,Y),O)
    def times(X,n):
        T=O
        while n:
            if n%2:T=plus(T,X)
            X=plus(X,X);n//=2
        return T
    def minus(X):return star(X,eta)
    assert all(plus(X,O)==X and plus(X,minus(X))==O for X in pts)
    # Explicit hyperplane correction, in the group with origin O.
    N=len(pts);com=[];els=[]
    for i,j in basis:
        Y=eps*j
        com.append(int((Y-i)%p!=0))
        if (Y-i)%p==0: els.append(O);continue
        Q=norm(((i+Y)**2,i*Y,1));assert Q in qset
        els.append(plus(times(Q,3),minus(eta)))
    # Determine the abelian group and all ell-quotient rows by exact finite
    # search: ell*E is a subgroup, and span extensions select a true basis.
    local={}
    for ell in sorted(set(s.factorint(N))|{3}):
        ell=int(ell)
        zero={times(X,ell)for X in pts}
        cos={X:() for X in zero}
        dims=0
        for X in pts:
            if X in cos:continue
            dims+=1;base=cos;cos={}
            for k in range(ell):
                a=times(X,k)
                for b,z in base.items():
                    key=plus(a,b)
                    assert key not in cos
                    cos[key]=z+(k,)
            if len(cos)==N:break
        assert len(cos)==N
        rows=[[cos[X][j]for X in els]for j in range(dims)]
        if ell==3:rows.append(com)
        assert all(len(row)==16 for row in rows)
        local[ell]={'elliptic_dimension':dims,'reduction_rows':rows,'rank':rank(rows,ell)}
    return dict(prime=p,sign=eps,elliptic_order=N,chosen_origin=O,hyperplane_minus_3origin=eta,
                component_mod3=com,elliptic_images=els,local=local)

if __name__=='__main__':
    fdata=json.loads((here.parents[1]/'general/length7-factors/factors.json').read_text())['data']
    r60=[sum(z['frobenius'])for z in fdata if z['prime']==13 and (z['residue']-60)%13==0]
    assert r60==[20803743] and r60[0]%2==1
    assert s.factorint(D).keys()=={2,3,5,7,197}
    assert s.expand(H.subs({u:4*v,h:1}))==7*v**3-70*v**2+147*v-36
    out=[]
    for row in ratios:
        a,b=row['a'],row['b'];sol=[]
        for eps in (1,-1):
            for p,e in s.factorint(b-eps*a).items():
                if p>7 and D%p and e==1:sol.append(fiber((a,b),p,eps))
        if not sol:continue
        ranks={}
        for ell in sorted({q for f in sol for q in f['local']}):
            rr=[r for f in sol for r in f['local'].get(ell,{}).get('reduction_rows',[])]
            ranks[ell]=rank(rr,ell)
        out.append(dict(a=a,b=b,places=sol,joint_ranks=ranks))
    print(json.dumps(out,indent=2))
