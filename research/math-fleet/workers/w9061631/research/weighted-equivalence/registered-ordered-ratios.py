"""Exact local congruence test for short middle-to-last Egyptian denominator ratios."""
from math import gcd,isqrt
import json
M=278460
MASKS=[[11,"1594"],[19,"7558"],[23,"4178"],[29,"6588774"],[31,"1916651182"],[37,"12048781294"],[41,"1867241186814"],[43,"340798646"],[47,"18835637523434"],[53,"1235138021096878"],[59,"2323434605418366"],[61,"2273613226524528638"],[67,"3660145826484698782"],[71,"1904538357533391683582"],[73,"801827491959699061758"],[79,"90262783041439694060286"],[83,"1257535800131598351022014"],[89,"46407209737292398989844478"],[97,"13273208295288282532824480766"],[101,"2182831581441917915888233737982"],[103,"216860567636961622674791858174"],[107,"1534246092520493449164376367102"],[109,"131160268505048864256579317530622"],[113,"2086600993532990144149029168045694"],[127,"4624538610445492180189527913733283838"]]
MASKS=[(q,int(mask)) for q,mask in MASKS]
def divsqrt(k):
    d=next(j for j in range(1,k+1) if j*j%k==0)
    assert all((v*v%k==0)==(v%d==0) for v in range(k))
    return d
rows=[]
for k in range(1,111):
    ell=5*divsqrt(k)
    for F in range(1,5*k+2):
        if (5*k+1)%F or (F+1)%gcd(M,ell):continue
        if any(ell%q==0 and not (mask>>(-F%q))&1 for q,mask in MASKS):continue
        rows.append((k,F))
assert rows==[(25,9),(25,14),(110,19),(110,29)]
examples=[]
for p in (2882403784261,6948891609661):
    assert all(p%i for i in range(2,isqrt(p)+1))
    assert p%M==1 and all((mask>>(p%q))&1 for q,mask in MASKS)
    F,u,k=14,9,25
    x=(p+F)//5;t=(u*p+1)//5
    assert x*t%k==0
    y=x*t//k;z=p*t
    assert x<=y<=z and y%p and z%p==0 and 5*x*y*z==p*(y*z+x*z+x*y)
    assert (p+14)*z==125*p*y
    examples.append([p,x,y,z])
print(json.dumps({"conductor_window":[1,110],"surviving_pairs":rows,"equality_triples":examples},indent=2))
