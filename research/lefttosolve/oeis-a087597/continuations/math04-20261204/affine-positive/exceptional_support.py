"""Exact order table and descending prime supports when the largest joint prime is Q."""
from math import isqrt
import hashlib
import json
from pathlib import Path

Q=56598313


def factors(n):
    seen=[]
    p=2
    while p*p<=n:
        if not n%p:
            seen.append(p)
            while not n%p:n//=p
        p=3 if p==2 else p+2
    if n>1:seen.append(n)
    return seen


def order(p):
    assert p>=3 and not any(p%i==0 for i in range(2,isqrt(p)+1))
    v=p-1
    for factor in factors(v):
        while not v%factor and pow(10,v//factor,p)==1:v//=factor
    return v


def run():
    support={3,487,Q}
    while True:
        extra={p for q in support for p in factors(order(q)) if p not in (2,5)}
        if extra<=support:break
        support|=extra
    rows=[]
    for p in sorted(support):
        single=order(p)
        square=single if pow(10,single,p*p)==1 else p*single
        assert pow(10,square,p*p)==1
        rows.append(dict(p=p,order_p=single,order_p_squared=square,
                         squared_prime_order_divides_Q_minus_1=(Q-1)%square==0))
    assert [r['p'] for r in rows if r['squared_prime_order_divides_Q_minus_1']]==[3,Q]
    assert order(Q)==Q-1 and pow(10,Q-1,Q**3)==1+8959218*Q**2
    return dict(largest_joint_prime=Q,largest_prime_order=order(Q),largest_prime_wieferich_depth=2,
                order_prime_divisor_cofactors={str(p):(Q-1)//p for p in factors(Q-1)},
                support_rows=rows,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':print(json.dumps(run(),indent=2))
