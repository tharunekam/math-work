"""Independent trial-prime scan and a constructive check of simultaneous local lifts."""
from math import isqrt, lcm
from time import perf_counter
import json


def primes(limit):
    small = []
    for k in range(2, isqrt(limit) + 1):
        if all(k % p for p in small if p*p <= k):
            small.append(k)
    for n in range(3, limit+1, 4):
        if all(n % p for p in small if p*p <= n):
            yield n


def shape(n):
    if n % 8 in (1,2,5):
        return 16,16
    if n % 8 in (3,6):
        return 1,16
    return 1,1


def lift_step(g, e, coefficient, other, n, p, period):
    m = p**3
    step = period * (p-1)
    w = pow(g, step, m)
    k = ((w-1)//p) % p
    assert w % p == 1 and k
    inv = pow(k,-1,p)
    goal = ((n-other-p*p) * pow(coefficient*pow(g,e,m),-1,m)) % m
    assert goal % p == 1
    lo = ((goal-1)//p * inv) % p
    hi = (((goal*pow(w,-lo,m)%m)-1)//(p*p)*inv) % p
    return e + step*(lo+p*hi)


def witness(n, good, extra):
    a,c = shape(n)
    b,d,period = 2,0,1
    used = set()
    for p in good:
        m = p**3
        if p == 7:
            # Only 3 can have been processed. Its first term is zero modulo 27.
            for shift in range(3):
                if all((a*pow(9,b+shift+j,p)+c*pow(25,d,p)-n)%p for j in (0,1)):
                    b += shift
                    break
            else:
                raise AssertionError("no rotation protects the two repeated classes")
        hits = [j for j in range(5) if (n-a*pow(9,b+j,p)-c*pow(25,d,p))%p==0]
        if p!=3:
            assert len(hits)<=1
        if hits:
            j = hits[0]
            if p!=3 and pow(9,p-1,p*p)!=1:
                b = lift_step(9,b,a*9**j,c*pow(25,d,m),n,p,period)
            else:
                d = lift_step(25,d,c,a*pow(9,b+j,m),n,p,period)
            used.add(p)
        period = lcm(period,p*p*(p-1))
        b = 2+(b-2)%period
        d %= period
        for j in range(5):
            rem = (n-a*pow(9,b+j,m)-c*pow(25,d,m))%m
            assert rem%p or (rem%(p*p)==0 and rem!=0)
    candidates = [j for j in range(5) if all((n-a*pow(9,b+j,p)-c*pow(25,d,p))%p for p in extra)]
    assert candidates
    for p in extra:
        period = lcm(period,p-1)
    j = candidates[0]
    for p in (*good,*extra):
        for delta_b,delta_d in ((0,0),(1,2),(3,1)):
            m=p**3
            s = (n-a*pow(9,b+j+delta_b*period,m)-c*pow(25,d+delta_d*period,m))%m
            assert s%p or (s%(p*p)==0 and s!=0)
    return used


def main():
    begin=perf_counter()
    limit=1_100_000
    ps=list(primes(limit))
    rare=[(p,(pow(5,p-1,p*p)-1)//p) for p in ps if p!=3 and pow(3,p-1,p*p)==1]
    assert rare==[(11,7),(1006003,31506)]
    scan=perf_counter()-begin
    # Deliberately treat four ordinary primes as unliftable to exercise selection.
    extra=(67,71,79,83)
    ordinary=[p for p in ps if p<100 and p not in extra]
    tested,used=0,set()
    start=perf_counter()
    for n in range(2,1537):
        if n%4:
            used.update(witness(n,ordinary,extra))
            tested+=1
    print(json.dumps(dict(scan_bound=limit,inert_primes=len(ps),exception_for_3_and_quotient_5=rare,
                          scan_wall_seconds=round(scan,3),tested_inputs=tested,
                          good_primes=ordinary,modeled_exceptions=extra,actually_lifted=sorted(used),
                          construction_wall_seconds=round(perf_counter()-start,3)),indent=2))

if __name__=='__main__':
    main()
