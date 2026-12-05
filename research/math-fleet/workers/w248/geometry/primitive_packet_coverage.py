"""Exact finite certificate for the geometric multiscale Fourier covering inequality."""
from fractions import Fraction as F
import json

theta=F(29,40)
sigma=F(2567,1000)
eta=F(433,1000)
left=2/sigma
right=1/eta

def f(z):
    return max(F(0), min(sigma*z-2, 1-eta*z))

def certificate():
    # For d=n^{theta^j u}, u in [theta,1], z=1/u.
    # Active offsets i-j can only be -2, -1, 0, 1.
    assert theta**-3>right and theta**2/theta<left
    cases=[]
    for j in range(4):
        offsets=[k for k in (-2,-1,0,1) if k>=-j]
        weights={k:(2 if k==-j else 1) for k in offsets}
        b={F(1),1/theta}
        for k in offsets:
            for p in (left,F(1),right):
                z=p/theta**k
                if 1<=z<=1/theta:
                    b.add(z)
        values=[(z,sum(w*f(theta**k*z) for k,w in weights.items())) for z in sorted(b)]
        m=min(v for _,v in values)
        assert m>F(1007,1000)
        cases.append(dict(j=j if j<3 else 'all j>=3',weights=weights,
                          minimum=str(m),breakpoints=[[str(z),str(v)] for z,v in values]))
    assert F(5335,1000)*(2+theta/(1-theta))==F(4947,200)
    # Elementary rational constants for ln(phi) and the earlier Lyapunov estimate.
    # ln(phi)>0.48121; see the previously stored certified Lyapunov calculation.
    assert F(5335,1000)*F(48121,100000)>sigma
    assert F(5335,1000)*(4*F(260820635,10**9)-2*F(48121,100000))<eta
    return {'cost':str(F(4947,200)),'minimum_coefficient':'greater than 1.007',
            'breakpoint_cases':cases}

if __name__=='__main__':
    print(json.dumps(certificate(),indent=2))
