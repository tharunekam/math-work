"""Independent shifted half-plane root counts for the genuine 9-square numerator."""
from fractions import Fraction as F
from math import comb, gcd, lcm
from functools import reduce
from check_square_all_orders import square_numerator

def signs(P, cut):
    d=len(P)-1
    q=[(-1)**j * sum(P[i]*comb(i,j)*cut**(i-j) for i in range(j,d+1)) for j in range(d+1)]
    b=lcm(*(c.denominator for c in q))
    descending=[int(b*c) for c in reversed(q)]
    if descending[0]<0:descending=[-x for x in descending]
    a,b=descending[::2],descending[1::2]
    b+= [0]*(len(a)-len(b))
    out=[a[0],b[0]]
    for _ in range(d-1):
        if not b[0]:raise ValueError("zero pivot")
        c=[(b[0]*a[i]-a[0]*b[i])*(1 if b[0]>0 else -1) for i in range(1,len(a))]+[0]
        g=reduce(gcd,c)
        if not g:raise ValueError("zero row")
        c=[y//g for y in c]
        a,b=b,c
        out.append(c[0])
    assert all(out)
    return ''.join('+' if v>0 else '-' for v in out)

P,_=square_numerator(9)
for cut,count in [(F(1),2),(F(29013,32768),0),(F(232105,262144),2)]:
    s=signs(P,cut)
    changes=sum(a!=b for a,b in zip(s,s[1:]))
    assert changes==count
    print(cut,s,changes)
