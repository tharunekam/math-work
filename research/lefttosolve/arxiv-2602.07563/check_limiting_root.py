"""Certify monotonicity and isolate the limiting scaled zero, using integer intervals."""
from fractions import Fraction as F
from math import comb
from decimal import Decimal, getcontext
import json
R=F(6,5)
M=8*3**6
N=165
D=2**256

def updiv(x,y):
    return -((-x)//y)

def coefficients():
    zero=(0,0);one=(D,D)
    old={(s,0):one for s in range(1,N+2)}
    sums=[one]
    for r in range(1,N+1):
        cur={}
        for s in range(1,N-r+2):
            for d in range(1,r+1):
                a,b=old.get((s,d),zero);c,e=old.get((s+1,d),zero);f,g=old.get((s,d-1),zero)
                cur[s,d]=((a-e-g)//(s*d),updiv(b-c-f,s*d))
        sums.append(tuple(map(sum,zip(*(cur[1,d] for d in range(1,r+1))))))
        old=cur
    return [one]+[(a-e,b-c) for (a,b),(c,e) in zip(sums[1:],sums)]

def bounds_at(c,t):
    a=b=0
    for l,h in reversed(c):
        a=a*t+F(l,D);b=b*t+F(h,D)
    err=M*(t/R)**(N+1)/(1-t/R)
    return a-err,b+err

def report():
    c=coefficients()
    b=[sum(F((i+1)*c[i+1][1]*comb(j,i),D*comb(N-1,i)) for i in range(j+1))
       for j in range(N)]
    x=1/R
    differr=M*x**(N+1)*((N+1)/(1-x)+x/(1-x)**2)
    maxbern=max(b)
    assert maxbern+differr < -F(2,5)
    for j,a in enumerate([F(1),F(-2),F(1),-F(7,48)]):
        assert F(c[j][0],D)<=a<=F(c[j][1],D)
    tail=sum(F(j*max(abs(v) for v in c[j]),D) for j in range(4,N+1))
    assert tail<F(61,1000) and differr<F(1,10**6)
    assert -F(7,16)+tail+differr<-F(3,8)
    a,b=F(0),F(1)
    for _ in range(65):
        t=(a+b)/2
        l,h=bounds_at(c,t)
        if h<0:b=t
        elif l>0:a=t
        else:raise AssertionError('insufficient enclosure')
    getcontext().prec=28
    return dict(degree=N,integer_precision_bits=256,uniform_bound=M,
                derivative_bernstein_upper=float(maxbern),derivative_tail_upper=float(differr),
                complex_cubic_tail_upper=float(tail),complex_derivative_real_upper='-3/8',
                root_lower=str(a),root_upper=str(b),
                lower_decimal=str(Decimal(a.numerator)/Decimal(a.denominator)),
                upper_decimal=str(Decimal(b.numerator)/Decimal(b.denominator)))
if __name__=='__main__':
    print(json.dumps(report(),indent=2))
