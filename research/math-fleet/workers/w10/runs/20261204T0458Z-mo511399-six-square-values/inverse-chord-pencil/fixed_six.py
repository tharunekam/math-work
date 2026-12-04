"""Explicit necessary finite Thue equations for two fixed six-mark choices."""
from sympy import Poly,Rational,Symbol,cancel,factor,resultant,ilcm,igcd
from symbolic import forms,h
from pathlib import Path
import json
D=Path(__file__).resolve().parent
out=[]
for z in [16,18]:
    pairs=[(8,89),(4,17),(z,4870844)]
    f=forms(pairs)
    n,d=f['C'].as_numer_denom()
    N,Dn=Poly(n,h,domain='ZZ'),Poly(d,h,domain='ZZ')
    cg=igcd(N.content(),Dn.content())
    n,d=n/cg,d/cg
    # C(p/q) = q*N_h(p,q)/D_h(p,q), where deg N=3, deg D=4.
    # A common divisor divides the homogeneous resultant Res(D_h,q*N_h).
    # Multiplicativity gives |lc(D)*Res(D,N)|; coefficients are integers.
    N,Dn=Poly(n,h,domain='ZZ'),Poly(d,h,domain='ZZ')
    R=abs(int(Dn.LC()*resultant(Dn.as_expr(),N.as_expr(),h)))
    m=cancel(f['Delta']/d)
    assert R and Dn.degree()==4 and N.degree()==3 and Dn.is_irreducible and m.is_Rational
    out.append(dict(pairs=pairs,N=[int(x) for x in N.all_coeffs()],D=[int(x) for x in Dn.all_coeffs()],
                    homogeneous_resultant=R,Delta_over_D=str(m),denominator_irreducible_over_Q=True,
                    status='finite necessary quartic Thue equations; no enumeration of solutions performed'))
(D/'fixed-six.json').write_text(json.dumps(out,indent=2)+'\n')
print('resultant decimal lengths',[len(str(r['homogeneous_resultant']))for r in out])
