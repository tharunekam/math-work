"""One-pole affine sections on the split-root conic; finite slope-resultant check."""
import sympy as S
from pathlib import Path
import json
import conic_lines as H
k,v,r,z=H.k,H.v,H.r,H.z
q,rho=S.symbols('q rho'); f=H.f
def run(kind):
 par=q if kind=='Q' else k; kval=(q*q-1)/(q*q+1) if kind=='Q' else k
 sub=lambda t:f(S.sympify(t).subs(k,kval))
 A=sub(S.Poly(H.C,r).nth(1));B=sub(S.Poly(H.C,r).nth(0))
 A0,A1=[S.Poly(A,v).nth(i) for i in (0,1)];B0,B1,B2=[S.Poly(B,v).nth(i) for i in (0,1,2)]
 T=S.fraction(f(rho*rho+A1*rho+B2))[0];w=f(2*rho+A1);jn=f(-A0*rho-B1)
 L=w*r-w*rho*v-jn;U0=f(jn*jn+A0*jn*w+B0*w*w)
 def eveneq(V,a,b):return f(a*a-A.subs(v,V)*a*b+B.subs(v,V)*b*b)
 def res(poly):
    P=S.fraction(f(poly))[0]
    P=S.fraction(f(S.rem(P,T,rho)))[0]
    return f(S.resultant(T,P,rho))
 rows=[]
 if kind=='zero':
    vals=[('I',S.Integer(1)),('O',S.Integer(0)),('Z',sub(H.Z))]
    checks=[]
    for name,V in vals:
        # X=-L/ell with our L equal to w times the original affine form.
        xa=U0+w*w*(-w*rho*V-jn);xb=w**3
        checks.append((name,res(eveneq(V,xa,xb)),f(w*w*L/U0)))
 else:
    U=sub(H.P) if kind=='P' else q*q
    if kind=='P':rs=[-k*k,(2*k+1)/k**2]
    else:rs=[f((-A.subs(v,U)+s*4*q)/2) for s in (-1,1)]
    checks=[]
    for rv in rs:
        V0=f(U*L.subs({v:U,r:rv}));coef1=v*(U-1)*w;coef0=V0*(1-v)+v*(U-1)*(-w*rho*v-jn)
        NN=f((coef0**2-A*coef0*coef1+B*coef1**2)/(v-U))
        N,D=S.fraction(NN);assert S.degree(D,v)==0 and S.degree(N,v)<=3
        hs=[S.Poly(N,v).nth(i) for i in range(4)]
        assert S.rem(hs[3],T,rho)==0
        checks.append((str(rv),res(hs[1]**2-4*hs[0]*hs[2]),f(-1+(U-1)*L/V0)))
 for label,G,X in checks:
    assert G
    cand=sorted(t for t in S.ground_roots(G,par) if (H.allowed(t) if par==k else t>0 and t!=1))
    ans=[];rs={}
    for t in cand:
        kval0=f(kval.subs(par,t));slopes=list(S.ground_roots(T.subs(par,t),rho));rs[str(t)]=list(map(str,slopes))
        for rh in slopes:
            xx=f(X.subs({par:t,rho:rh}));pp=f(xx.subs({v:H.Nv/H.D,r:H.Nr/H.D}).subs(k,kval0))
            vv=f((H.Nv/H.D).subs(k,kval0));cc=f((H.Nc/H.D**2).subs(k,kval0))
            if H.sqtest((1+pp)*(1+vv*pp)*(1+cc*pp)):ans.append([str(kval0),str(xx)])
    row=dict(case=kind,label=label,resultant=str(G),candidates=list(map(str,cand)),rational_slopes=rs,solutions=ans)
    print(kind,label,'candidates',cand,'ans',ans,flush=True);rows.append(row)
 return rows
if __name__=='__main__':
 import sys
 kind=sys.argv[1];rows=run(kind);Path(__file__).with_name('conic-onepole-'+kind+'.json').write_text(json.dumps(rows,indent=2)+'\n')
