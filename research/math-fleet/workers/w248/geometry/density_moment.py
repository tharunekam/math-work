from decimal import Decimal, getcontext
from fractions import Fraction as F
from pathlib import Path
import json
getcontext().prec=85
m=159200; K=12; C=100000; scale=10**50

def P20(f):
    a,b=2,f
    for _ in range(2,21):
        a,b=b,f*b-a
    return b

def entry(k,l):
    f=[(e*k*l-1)**2+k*k+l*l+1 for e in [-1,1]]
    return F(sum(P20(v) for v in f),m**(k+l+2))

def u(k):
    return F((k+1)**40,m**(k+1))

def dec(x):
    return Decimal(x.numerator)/Decimal(x.denominator)
T=[[entry(k,l) for l in range(1,K+1)] for k in range(1,K+1)]
v=[Decimal(1)]*K
for _ in range(40):
    v=[sum(dec(M)*w for M,w in zip(row,v)) for row in T]
    M=max(v);v=[x/M for x in v]
weights=[max(1,int(w*scale)) for w in v]
w=[F(h,scale) for h in weights]
ratio=F(K+3,K+2)**40/m
assert ratio<F(1,100)
tail=u(K+1)**2/(1-ratio**2)
rows=[(sum(x*y for x,y in zip(row,w))+2*C*u(i)*tail)/w[i-1] for i,row in enumerate(T,1)]
tail_row=F(2,C)*sum(u(i)*w[i-1] for i in range(1,K+1))+2*tail
assert max([tail_row]+rows)<F(999,1000)
# Log(m) upper bound from exp(t)>= its positive Taylor partial sum.
def exp_lower(t,n):
    total=F(1);term=F(1)
    for k in range(1,n+1):
        term=term*t/k;total+=term
    return total
log_upper=F(119780,10000) # 11.978
assert exp_lower(log_upper,90)>m
ep=4*F(336,100)*log_upper-160
assert ep<F(985,1000)
res={'moment':80,'m':m,'cutoff':K,'tail_multiplier':C,'weight_denominator':str(scale),'weight_numerators':list(map(str,weights)),'finite_row_ratio_upper_decimal':[str(dec(x)) for x in rows],'tail_row_upper_decimal':str(dec(tail_row)),'Schur_bound':'999/1000','log_m_rational_upper':str(log_upper),'word_count_exponent_rational_upper':str(ep),'exact_rational_checks':'all_passed'}
print(json.dumps(res,indent=2))
