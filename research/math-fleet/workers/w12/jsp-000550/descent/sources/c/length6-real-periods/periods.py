"""Rigorous real logarithms on the four length-six integral elliptic models."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys
from flint import acb, acb_poly, arb, ctx, fmpq

sys.set_int_max_str_digits(0)
CASES={"2":(1,2),"5":(1,5),"10":(1,10),"5over2":(2,5)}

def rational_ball(s):
    q=Fraction(s)
    return arb(fmpq(q.numerator,q.denominator))

def interval(x,digits):
    y=x*10**digits
    lo=y.lower().floor().unique_fmpz()
    hi=y.upper().ceil().unique_fmpz()
    assert lo is not None and hi is not None and 0<=int(hi)-int(lo)<=2
    return [str(lo),str(hi)]

def compute(label,digits,coordinates,quadrature=False):
    a,b=CASES[label]
    ctx.dps=digits+45
    tol=arb(10)**(-digits-15)
    r=arb(b)/a
    A=-8*a*b
    B=5*a**2*b**2
    C=a**2*b**2*(9*b*b+32*a*b+9*a*a)
    f=acb_poly([C,B,A,1])
    discr=A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C
    assert discr<0
    roots=f.roots(tol=tol/10000,maxprec=ctx.prec*5)
    e=next(q.real for q in roots if q.imag.contains(0))
    u=next(q for q in roots if q.imag>0)
    assert u.conjugate().overlaps(next(q for q in roots if q.imag<0)) and e<u.real
    d=abs(u-e)
    m=(1+(u.real-e)/d)/2
    assert 0<m<1
    K=acb(m).elliptic_k().real
    omega=2*K/d.sqrt()
    real_rf=2*acb.elliptic_rf(acb(0),e-u,e-u.conjugate())
    assert real_rf.imag.contains(0) and real_rf.real.overlaps(omega)
    star=2*(u-e).sqrt()*(acb((u-e)/(u.conjugate()-e)).elliptic_k())/f.derivative()(e).real.sqrt()
    assert star.imag>0 and (2*star.real).overlaps(omega)
    two_theta=2/(omega*star.imag)
    def legendre(v):
        res=acb.elliptic_f(acb(v),acb(m)).real
        if quadrature:
            t=acb.integral(lambda q,analytic:1/(1-m*q.sin()**2).sqrt(analytic=analytic),0,v,
                           rel_tol=tol,abs_tol=tol,deg_limit=max(160,2*digits),depth_limit=128)
            assert t.is_finite() and t.imag.contains(0) and t.real.overlaps(res)
        return res
    if quadrature:assert legendre(arb.pi()/2).overlaps(K)
    def log(x,y):
        assert not y.contains(0) and x>e and (y*y-f(x).real).contains(0)
        rf=acb.elliptic_rf(acb(x-e),x-u,x-u.conjugate())
        assert rf.imag.contains(0) and rf.real>0
        t=((x-e)/d).sqrt()
        assert not (t-1).contains(0)
        if t<1:
            val=(2*K-legendre(2*t.atan()))/(2*d.sqrt())
        else:
            val=legendre(2*(1/t).atan())/(2*d.sqrt())
        assert val.overlaps(rf.real)
        return -val if y>0 else val
    points=[]
    for sc,tc in coordinates:
        qx,qy=Fraction(sc),Fraction(tc)
        assert qy*qy==qx*(qx*(qx+A)+B)+C
        points.append((rational_ball(sc),rational_ball(tc)))
    gamma=r.root(3)
    h=2*(gamma**2-r)
    x=(2*r*(h+r)+3*r*gamma)/gamma**2
    y=((x*x-4*r*r)*gamma-3*r*x-6*r**3)/(2*r)
    points.append((x*a*a,y*a**3))
    logs=[]
    for x,y in points:
        z=2*log(x,y)
        slope=(3*x*x+2*A*x+B)/(2*y)
        xx=slope*slope-A-2*x
        yy=slope*(x-xx)-y
        check=log(xx,yy)
        assert sum((z-check-k*omega).contains(0) for k in (-1,0,1))==1
        logs.append(z)
    assert all(abs(v)<arb(23)/10 for v in logs+[omega])
    assert 1/omega<arb(3)/2 and 0<two_theta<19
    assert all(two_theta*v*v<100 for v in logs+[omega])
    return {'denominator_power_of_ten':digits,'real_period_columns':[[interval(omega,digits)]],
            'two_point_logs_rows':[[interval(v,digits)] for v in logs],
            'inverse_real_period_matrix':[[interval(1/omega,digits)]],
            'canonical_2theta_hermitian_matrix':[[interval(two_theta,digits)]]}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('ratio',choices=CASES)
    p.add_argument('--basis',required=True)
    p.add_argument('--digits',type=int,required=True)
    p.add_argument('--quadrature',action='store_true')
    o=p.parse_args()
    data=json.loads(Path(o.basis).read_text())
    print(json.dumps(compute(o.ratio,o.digits,data[o.ratio],o.quadrature),indent=2))
