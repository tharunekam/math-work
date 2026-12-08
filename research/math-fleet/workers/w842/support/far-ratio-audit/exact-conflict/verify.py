import json
from fractions import Fraction
from math import isqrt
from sympy import Poly, Symbol, expand

# Exact adjacent monotonicity for E=74, with q=74+x.
x = Symbol('x')
M = 6*x + 518
A = 30*x + 3108
D = M*(M-1)
N = A**2*(2*D-A)**2
H = 2*D**3
assert expand(2*D-A) == 72*x**2+12390*x+532504
p = Poly(N*H.subs(x,x+1)-N.subs(x,x+1)*H,x)
coefficients = [int(v) for v in p.all_coeffs()]
assert len(coefficients)==11 and min(coefficients)>0

# Independently check the general derivative identity over integer polynomials.
m,e = Symbol('m'),Symbol('e')
a = 5*m+7*e
d = m*(m-1)
n = a**2*(2*d-a)**2
h = 2*d**3
f = 294*e**2*m-147*e**2-28*e*m**3+322*e*m**2-84*e*m+40*m**3+35*m**2
assert expand(n.diff(m)*h-n*h.diff(m)-2*d**2*a*(2*d-a)*f)==0

def exact(q,e):
    M=6*q+e; A=30*q+12*e; D=M*(M-1)
    return Fraction(A*A*(2*D-A)**2,2*D**3)

def union(q,e):
    M=6*q+e; A=30*q+12*e
    return Fraction(2*A*A,M*(M-1))

rows=[]
for S in range(86,363):
    cap=453*((S-2)*(S-3)//2+3)
    def t(q): return (4*q-1)*(4*q-2)//2+2
    q=isqrt(2*cap)//4
    while t(q+1)<cap: q+=1
    while t(q)>=cap: q-=1
    assert t(q)<cap<=t(q+1)
    assert q>74+(S+1)//2 and 3*q>740+9*((S+1)//2)
    correction=union(q,74)-exact(q,74)
    assert correction>0
    rows.append((S,q,correction))
min_row=min(rows,key=lambda row:row[2])
min_millionths=int(10**6*min_row[2])
assert min_millionths==22230
checks=0
for E in range(2,101):
    for q in range(max(E,8),max(E,8)+500):
        if 6*q+E<48: continue
        assert exact(q+1,E)<exact(q,E)
        checks+=1
print(json.dumps(dict(orders=len(rows),minimum_correction_at=min_row[0],minimum_correction_q=min_row[1],minimum_correction_millionths=min_millionths,old_slack_millionths=86276,new_certified_slack_millionths=86276+min_millionths,positive_coefficients=coefficients,adjacent_regressions=checks),indent=2))
