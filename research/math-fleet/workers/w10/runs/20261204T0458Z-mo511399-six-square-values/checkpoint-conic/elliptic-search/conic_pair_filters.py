"""Complete the remaining two-pole affine collision cases on the split conic."""
import sympy as S
import conic_lines as A
from itertools import product
from pathlib import Path
import json,sys
k,v,r,z=A.k,A.v,A.r,A.z
q,beta=S.symbols('q beta')
f=A.f
def pol(expr):return S.fraction(f(expr))[0]
def test(kind):
 if kind=='IP':
    par=k;k0=k;rr1=[-1,-2*k*k+2*k+3];rr2=[-k*k,(2*k+1)/k**2];u1=1;u2=1/k**2
 else:
    par=q;k0=(q*q-1)/(q*q+1);h=q*q
    trace=f((-S.Poly(A.C,r).nth(1)).subs({v:h,k:k0},simultaneous=True))
    rr2=[f((trace+s*4*q)/2) for s in (-1,1)];u2=h
    if kind=='IQ':
        rr1=[-1,f((-2*k*k+2*k+3).subs(k,k0))];u1=1
    else:
        assert kind=='PQ';u1=f(1/k0**2);rr1=[f(-k0*k0),f((2*k0+1)/k0**2)]
 sub=lambda x:f(S.sympify(x).subs(k,k0))
 Z= sub(A.Z); D,Nv,Nr,Nc=map(sub,(A.D,A.Nv,A.Nr,A.Nc))
 ac=sub(S.Poly(A.C,r).nth(1));bc=sub(S.Poly(A.C,r).nth(0))
 def loc(vv,rs):
    if vv==1:return sub(A.base) if rs==-1 else None
    return f((rs+1)/(vv-1))
 def ratroots(expr):
    return [t for t in S.ground_roots(expr,par) if (A.allowed(t) if kind=='IP' else t>0 and t!=1)]
 rows=[]
 for a,b in product(rr1,rr2):
    a=S.sympify(a);b=S.sympify(b);u1=S.sympify(u1)
    L=f(a+(b-a)*(v-u1)/(u2-u1))
    L0=f((v-u1-u2)/(u1*u2))
    X=f(L0+beta*(r-L)); NR=f(X.subs({v:Nv/D,r:Nr/D})*D)
    Q2=f((D*D+Nv*NR)/(A.fac(loc(u1,a))*A.fac(loc(u2,b))))
    N2,D2=S.fraction(Q2);assert S.degree(D2,z)==0 and S.degree(N2,z)<=2
    graw=pol(A.co(N2,1)**2-4*A.co(N2,0)*A.co(N2,2))
    content,gprimitive=S.Poly(graw,beta).primitive();g=gprimitive.as_expr()
    content_ks=set(ratroots(content)); assert not ratroots(D2)
    av=f(X.subs(r,0)); norm=f((1+av)**2-ac*(1+av)*beta+bc*beta*beta)
    cond=[('0+Z',[pol(norm.subs(v,0)),pol(norm.subs(v,Z))]),('tangent',[pol(f(S.discriminant(norm,v)/beta**2))])] if kind=='PQ' else [('0',[pol(norm.subs(v,0))])]
    for name,polys in cond:
        res=[f(S.resultant(g,T,beta)) for T in polys]
        G=f(S.gcd_list([R for R in res if R])) if any(res) else S.Integer(0)
        row=dict(pair=kind,root1=str(a),root2=str(b),case=name,resultant=str(G),candidates=[],solutions=[])
        if not G:
            row['generic_common_gcd']=str(f(S.gcd_list([g]+polys)));rows.append(row);continue
        for s in sorted(set(ratroots(G))|content_ks):
            # If the two collision values agree then k is outside the label assumptions.
            if f(S.sympify(u1-u2).subs(par,s))==0:continue
            eqs=[pol(T.subs(par,s)) for T in [graw]+polys]
            gg=f(S.gcd_list([T for T in eqs if T])) if any(eqs) else S.Integer(0)
            if not gg:
                row['candidates'].append([str(s),'undetermined']);continue
            vec=[t for t in S.ground_roots(gg,beta) if t]
            row['candidates'].append([str(s),list(map(str,vec))])
            for b0 in vec:
                y=f(((D+NR)*(D*D+Nv*NR)*(D**3+Nc*NR)).subs({par:s,beta:b0}))
                if A.sqtest(y):row['solutions'].append(dict(k=str(f(k0.subs(par,s))),x=str(f(X.subs({par:s,beta:b0})))))
        rows.append(row);print(kind,name,'roots',row['candidates'],'solutions',row['solutions'],flush=True)
 return rows
if __name__=='__main__':
 kind=sys.argv[1];rows=test(kind)
 Path(__file__).with_name('conic-pair-'+kind+'.json').write_text(json.dumps(rows,indent=2)+'\n')
