"""Search for two extra conjugate affine witnesses over the split-root conic."""
import sympy as S
from pathlib import Path
from itertools import product
import json
k,v,r,z=S.symbols('k v r z')
def f(x): return S.factor(S.cancel(x))
def roots(x):return set(S.ground_roots(S.fraction(f(x))[0],k)) if x else set()
def allowed(x):return x!=0 and abs(x)<1
Z=-(k+2)/k;P=1/k**2;m=k*k*(1-k)/(1+k)
Nv=-k*k*z-k*k-2*k+z*z+3*z;D=k*k*z+k*k-2*k*z+z*z-z
Nr=f(-D+z*(Nv-D));Nc=f(D*D+m*Nv*(Nv-Z*D))
C=k**2*v**2+k**2*v*r+k**2*v+k**2*r-2*k*v*r-2*k-v*r-v+r**2-r-2
base=f(-S.diff(C,v).subs({v:1,r:-1})/S.diff(C,r).subs({v:1,r:-1}))
def loc(vv,rr):
 if vv==1:return base if rr==-1 else None
 return f((rr+1)/(vv-1))
def fac(q):return S.Integer(1) if q is None else z-q
def co(p,n):return S.Poly(p,z).nth(n)
def sqtest(p):
 num,den=S.fraction(f(p)); a,an=S.factor_list(num);b,bn=S.factor_list(den)
 return all(e%2==0 for _,e in an+bn) and S.sqrt(a/b).is_Rational

def run():
 out=[]
 for r1,rZ,rP in product([-1,-2*k*k+2*k+3],[-1,-3-2/k],[-k*k,(2*k+1)/k**2]):
    L=f(r1+(rZ-r1)*(v-1)/(Z-1))
    dif=f(rP-L.subs(v,P)); row=dict(r1=str(r1),rZ=str(rZ),rP=str(rP))
    if not dif:
        row['inconsistent']=True;out.append(row);continue
    beta=f((1-1/P)/dif);X=f(-1+beta*(r-L));NR=f((X.subs({v:Nv/D,r:Nr/D}))*D)
    Q2=f((D*D+Nv*NR)/(fac(loc(1,r1))*fac(loc(P,rP))))
    N2,D2=S.fraction(Q2);assert S.degree(D2,z)==0 and S.degree(N2,z)<=2
    discr=f(co(N2,1)**2-4*co(N2,0)*co(N2,2));row['x']=str(X);row['quadratic_discriminant']=str(discr)
    if discr:candidates=roots(discr)
    else:
        Q3=f((D**3+Nc*NR)/(fac(loc(Z,rZ))*fac(loc(P,rP))))
        N3,D3=S.fraction(Q3);assert S.degree(D3,z)==0 and S.degree(N3,z)==4
        A,B,C,E,F=[co(N3,i) for i in (4,3,2,1,0)]
        R1=f(8*A*A*E-B*(4*A*C-B*B));R2=f(64*A**3*F-(4*A*C-B*B)**2)
        polys=[S.fraction(a)[0] for a in (R1,R2) if a]
        if not polys:
            assert sqtest((D+NR)*(D*D+Nv*NR)*(D**3+Nc*NR))
            row['generic_square']=True;out.append(row);continue
        g=f(S.gcd_list(polys));row['quartic_gcd']=str(g);candidates=roots(g)|roots(A)
    row['candidates']=list(map(str,sorted(t for t in candidates if allowed(t))))
    row['solutions']=[]
    for v0 in sorted(t for t in candidates if allowed(t)):
        if not f(dif.subs(k,v0)):continue
        p=f(((D+NR)*(D*D+Nv*NR)*(D**3+Nc*NR)).subs(k,v0))
        if sqtest(p):row['solutions'].append([str(v0),str(f(X.subs(k,v0)))])
    out.append(row)
 return out
if __name__=='__main__':
 rows=run();Path(__file__).with_name('conic-universal-lines.json').write_text(json.dumps(rows,indent=2)+'\n')
 for row in rows:print({key:value for key,value in row.items() if key not in ('quadratic_discriminant','quartic_gcd')})
