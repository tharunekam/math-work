"""Conditional collision Q=(1+k)/(1-k) split if and only if Q is rational square."""
import sympy as S
import conic_lines as A
from itertools import product
from pathlib import Path
import json
q=S.symbols('q');u,v,r,z=A.k,A.v,A.r,A.z; f=A.f
k=(q*q-1)/(q*q+1)
def sub(t):return f(S.sympify(t).subs(u,k))
def rr(expr):return set(S.ground_roots(S.fraction(f(expr))[0],q))
Z,q2=sub(A.Z),q*q
trace=sub(-S.Poly(A.C,r).nth(1)).subs(v,q2)
Rval=[f((trace+s*4*q)/2) for s in (-1,1)]
D,Nv,Nr,Nc=map(sub,(A.D,A.Nv,A.Nr,A.Nc))
def loc(vv,rv):
 if vv==1:return sub(A.base) if rv==-1 else None
 return f((rv+1)/(vv-1))
def run():
 rows=[]
 for r1,rZ,rQ in product([S.Integer(-1),sub(-2*u*u+2*u+3)],[S.Integer(-1),sub(-3-2/u)],Rval):
    L=f(r1+(rZ-r1)*(v-1)/(Z-1));dif=f(rQ-L.subs(v,q2))
    row=dict(r1=str(r1),rZ=str(rZ),rQ=str(rQ))
    if not dif:row['inconsistent']=True;rows.append(row);continue
    beta=f((1-1/q2)/dif);X=f(-1+beta*(r-L));NR=f(X.subs({v:Nv/D,r:Nr/D})*D)
    Q2=f((D*D+Nv*NR)/(A.fac(loc(1,r1))*A.fac(loc(q2,rQ))))
    N2,D2=S.fraction(Q2);assert S.degree(D2,z)==0 and S.degree(N2,z)<=2
    delta=f(A.co(N2,1)**2-4*A.co(N2,0)*A.co(N2,2));row['x']=str(X);row['quadratic_discriminant']=str(delta)
    if delta:cand=rr(delta)
    else:
        # A quartic square, up to scalar, is necessary for 1+cx.
        Q3=f((D**3+Nc*NR)/(A.fac(loc(Z,rZ))*A.fac(loc(q2,rQ))))
        N3,D3=S.fraction(Q3);assert S.degree(D3,z)==0 and S.degree(N3,z)==4
        aa,b,c,e,ff=[A.co(N3,i) for i in (4,3,2,1,0)]
        aa1=f(8*aa*aa*e-b*(4*aa*c-b*b));aa2=f(64*aa**3*ff-(4*aa*c-b*b)**2)
        ps=[S.fraction(y)[0] for y in (aa1,aa2) if y]
        if not ps:
            row['generic_square']=bool(A.sqtest((D+NR)*(D*D+Nv*NR)*(D**3+Nc*NR)))
            rows.append(row);continue
        gg=f(S.gcd_list(ps));row['quartic_gcd']=str(gg);cand=rr(gg)|rr(aa)
    row['candidates']=list(map(str,sorted(y for y in cand if y>0 and y!=1)))
    row['solutions']=[]
    for t in sorted(y for y in cand if y>0 and y!=1):
        if not f(dif.subs(q,t)):continue
        yy=f(((D+NR)*(D*D+Nv*NR)*(D**3+Nc*NR)).subs(q,t))
        if A.sqtest(yy):row['solutions'].append(dict(q=str(t),k=str(f(k.subs(q,t))),x=str(f(X.subs(q,t)))))
    rows.append(row)
 return rows
if __name__=='__main__':
 rows=run();Path(__file__).with_name('conic-Q-lines.json').write_text(json.dumps(rows,indent=2)+'\n')
 for row in rows:print({key:value for key,value in row.items() if key in ('inconsistent','candidates','solutions','generic_square')})
