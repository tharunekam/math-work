"""Global test of integer parameter s on odd Chebyshev-power candidates from both split-factor pencils."""
import json
from math import isqrt
import sympy as S
T,s=S.symbols('T s')
V=2*T-1
def ypoly(poly,n):
    y=0
    for a in poly:y=y*n+a
    return y
def test(m,g):
    if g:
        P2=S.cancel((1+S.chebyshevt(m,2*V-1))/(2*V))
        N=S.cancel((T*P2-1)/(T-1))
        C=1+(2*T*T-1)*N
        G=2*C
    else:
        Y=S.chebyshevt(m,V);P=S.cancel(Y/V)
        N=S.cancel((T*V*P*P-1)/(T-1))
        C=1+(2*T*T-1)*N
        G=S.cancel((2*T+2)*P*P+(P*P-1)/(T-1))
        assert S.cancel(V*C/T-V*V*G)==0
    Z=S.Poly(G.subs(T,2*s*s-1),s,domain='QQ')
    H=S.Poly(S.sqrt(Z.LC())*s**(Z.degree()//2),s,domain='QQ')
    gap=Z-H*H
    while gap.degree()>=H.degree():
        H+=S.Poly(gap.LC()/(2*H.LC())*s**(gap.degree()-H.degree()),s,domain='QQ')
        gap=Z-H*H
    assert all(a.q==1 for a in H.all_coeffs()) and not gap.is_zero
    d=1 if gap.LC()>0 else -1
    low=H if d>0 else H-1
    polys=[low,Z-low**2,(low+1)**2-Z]
    def cert(b):
        return all(min(p.shift(b).all_coeffs())>=0 and p.eval(b)>0 for p in polys)
    hi=2
    while not cert(hi):hi*=2
    lo=1
    while hi-lo>1:
        mid=(hi+lo)//2
        if cert(mid):hi=mid
        else:lo=mid
    cutoff=hi
    coeff=[int(v) for v in Z.all_coeffs()]
    assert all(v.q==1 for v in Z.all_coeffs())
    hits=[]
    for n in range(2,cutoff):
        val=ypoly(coeff,n); y=isqrt(val)
        if y*y==val:
            t=2*n*n-1
            x=N.subs(T,t)
            abc=[t-1,2*t-1,2*t*t-1]
            f=S.prod(1+k*x for k in abc)
            assert x.is_Integer and x>0 and isqrt(f)**2==f
            hits.append(dict(s=n,abc=list(map(int,abc)),x=int(x),root=isqrt(f)))
    return dict(m=m,g=g,degree_Z=Z.degree(),integer_polynomial_part=str(H.as_expr()),
                sign_g_minus_H_squared=d,all_shifted_coefficients_nonnegative_at=cutoff,
                all_shifted_constants_strictly_positive=[str(p.eval(cutoff)) for p in polys],
                direct_tests=max(0,cutoff-2),hits=hits)
rr=[test(m,g) for g,ms in [(0,(3,5,7,9)),(1,(3,5,7,9,11,13,15))] for m in ms]
print(json.dumps(dict(complete_integer_parameters='every s>=2 per displayed branch and odd m',rows=rr),indent=2))
