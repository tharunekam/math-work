"""Check Kummer-class and quartic-to-elliptic identities for the dual candidates."""
import json,sympy as S
from itertools import combinations
from math import prod,isqrt
t,h,y=S.symbols('t h y');B=12*t+7;C=12*t*t+19*t+8;N=4*t+1
H=(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)
sumM=21*t+13;prodM=36*t*t+33*t+4
ratios=[]
for a in [1,B,C]:
 T=1+a*t;N1=1+a*N;Mprod=1+a*sumM+a*a*prodM
 hRatio=S.factor((1+a*H)/T);mRatio=S.factor(Mprod/(T*N1))
 for quotient in [hRatio,mRatio]:
    num,den=S.together(quotient).as_numer_denom()
    for z in [num,den]:
        scalar,factors=S.factor_list(z)
        assert scalar>0 and isqrt(int(scalar))**2==scalar and all(e%2==0 for p,e in factors)
 ratios.append([str(hRatio),str(mRatio)])
M=h*h-1
d=S.discriminant(36*t*t+(33-21*M)*t+M*M-13*M+4,t)
assert S.expand(d-9*(33*h**4-12*h*h+36))==0
X=33*h*h-4
assert S.expand(X**3+1140*X+4624-(33*h)**2*(33*h**4-12*h*h+36))==0
pt=[(-4,0),(0,68),(18,176),(50,432),(293,5049)]
assert all(Y*Y==X**3+1140*X+4624 for X,Y in pt)
assert 9==sum(1+(Y!=0) for X,Y in pt)
hh=[isqrt((x+4)//33) for x,_ in pt if (x+4)%33==0 and isqrt((x+4)//33)**2==(x+4)//33]
assert hh==[0,3]
orig=[1,55,276];T=[4,8,17,89,4870844]
found=[tr for tr in combinations(T,3) if all(isqrt(prod(1+a*x for x in tr))**2==prod(1+a*x for x in tr) for a in orig)]
print(json.dumps(dict(square_ratios=ratios,LMFDB="6336.ba2",num_integral_pts=9,nonnegative_y_points=pt,quartic_h=hh,dual_candidates=found)))
