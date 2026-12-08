"""Exact algebra replay for W102's all-k disjoint-plane argument.
No numerical cutoff is used in the four symbolic identities.
"""
from math import isqrt
import sympy as S

k, s, q, w, u, n, j = S.symbols('k s q w u n j')
C, h = k*(k-1), (k-1)**2
d = k*h
A, B, D = d*(j-h), 2*d*(j-h)-j*C, j*j-d*(j-h)
Ap = C*(h-w)
Bp = C*(2*h-k)-(2*C-k)*w
Dp = C*(k-1-w)+w*w
for old, new in ((A, Ap), (B, Bp), (D, Dp)):
    assert S.expand(old.subs(j,d-(k-1)*w)-h*new) == 0
print('three normalized coefficient identities: PASS')

U = 2*C*Dp-(k-w-1)*(Bp+Dp)
assert S.expand(U-(2*k**4-5*k**3+4*k*k-k+w**3+w*w*(k+1)
                  +k*k*w*(k-w)-4*k*k*w+3*k*w)) == 0
Bs, Ds = Bp.subs(w,k-s), Dp.subs(w,k-s)
L = (s-1)*Bs-C*Ds
assert S.expand(L.subs(s,3+u)-(k**4-7*k**3+15*k*k-13*k
    +u*(k**4-5*k**3+11*k*k-11*k)+u*u*(k*k-2*k))) == 0
T = (s-1)*Bs+(s+1-2*k)*(k-1)*Ds
R3 = k*k-3*k+(k-s)*k*(k-6)+2*(k-s)+1
Q = k**3-4*k*k+k*s+2*k-s
assert S.rem(S.expand(T-k*(R3+(q-3)*Q)),s*s+s-k*q,s) == 0
R2 = -2*k**3+20*k+6+(s-3)*(-k**3+3*k*k+8*k+2)
Q2 = k*(k**3-3*k*k+k*s-k-2)
assert S.rem(S.expand(T+(s-1)*Ds-(R2+(q-2)*Q2)),s*s+s-k*q,s) == 0
print('four universal polynomial identities: PASS')

# Independent small-k discriminant replay, without using the CRT filter.
count = 0
for ki in range(3,7):
    ci, hi, ni = ki*(ki-1), (ki-1)**2, ki+1
    di = ki*hi
    checked = 0
    for ji in range(ci,di*(ki+2)//(ki+1)+1):
        ai = di*(ji-hi)
        bi = 2*ai-ji*ci
        dd = ji*ji-ai
        if dd <= 0 or dd*ni*ni > bi*ni+ai:
            continue
        delta = bi*bi+4*dd*ai
        assert isqrt(delta)**2 != delta, (ki,ji,delta)
        checked += 1
    count += checked
    print(f'k={ki}: {checked} discriminants, 0 squares')
print(f'total={count}, small-k replay: PASS; SymPy {S.__version__}')
