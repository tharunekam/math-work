from fractions import Fraction as Q
from decimal import Decimal, localcontext
import json

def log_bounds(x, n=40):
    if x < 1:
        l,h=log_bounds(1/x,n); return -h,-l
    t=(x-1)/(x+1)
    v=2*sum((t**(2*k+1)/(2*k+1) for k in range(n)), Q(0))
    return v,v+2*t**(2*n+1)/((2*n+1)*(1-t*t))

A,a,b=Q(29,40),Q(17,100),Q(7,10)
d=A-3*a
assert A-4*a<a<d<b<A and A/a>4
# F(s)/(2e^gamma) <= 1/3 for s>=3, =1/s for 0<s<=3.
# f(s)/(2e^gamma) >= log(3)/4 for s>=4.
I=Q(1,3)*(log_bounds(d/a)[1]-(d-a)/b)
I+=a*(log_bounds(b/d)[1]/A+(1/A-1/b)*log_bounds((A-d)/(A-b))[0])
f=log_bounds(Q(3))[0]/4
eta=Q(1,4000)
T=Q(20001,10000)/b-1+(I+eta)/(f-eta)
assert T<Q(299,100)<3
with localcontext() as ctx:
    ctx.prec=30
    def disp(x): return str(Decimal(x.numerator)/Decimal(x.denominator))
    print(json.dumps(dict(A=str(A),a=str(a),b=str(b),d=str(d),I_upper=disp(I),f_lower=disp(f),eta=str(eta),threshold_upper=disp(T),strict_pass=T<Q(299,100)),indent=2))
