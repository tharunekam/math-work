"""Symbolic checks for the two norm-one reductions, lifting formulas and zero-place filters."""
import json
import sympy as S
T,s,p,q,r=S.symbols('T s p q r')
V=2*T-1
tr=2*s**2-1
ac,bc,cc=T-1,V,2*T*T-1
N=1+T*r
A,B,C=[1+d*N for d in (ac,bc,cc)]
zero=lambda e:S.cancel(e)==0
checks=[V*A-(T-1)*B-T,(A/T).cancel().subs(T,0)-(1-r),
        (B/T).cancel().subs(T,0)-(2-r),(C/T).cancel().subs(T,0)+r,
        V**2-4*T*(T-1)-1,(2*V-1)**2-4*V*(V-1)-1,
        (2*V*p*p-1)**2-V*(V-1)*(2*p*q)**2-1-4*V*p*p*(V*p*p-(V-1)*q*q-1),
        (T*V*V/V-1)/(T-1)-(2*T+1)]
assert all(zero(v) for v in checks)
for D in (T*(T-1),V*(V-1)):
    d=S.Poly(D.subs(T,tr),s);assert d.degree()==4 and d.gcd(d.diff()).degree()==0
controls=[]
for m in range(1,10,2):
    n=S.cancel((T*S.chebyshevt(m,V)**2/V-1)/(T-1))
    assert S.denom(n)==1 and S.degree(n,T)==2*m-1
    cneg=(1+cc*n).subs(T,-1)
    assert zero(cneg-(9-S.chebyshevt(m,3)**2)/6)
    assert (cneg==0)==(m==1)
    y=S.chebyshevt(m,2*V-1)
    assert (y.subs(T,0)==-3)==(m==1)
    controls.append(dict(m=m,g0_C_minus_one=str(cneg),g1_Y_zero=str(y.subs(T,0))))
print(json.dumps(dict(symbolic_identities=len(checks),quartic_squarefree_checks=2,odd_power_controls=controls),indent=2))
