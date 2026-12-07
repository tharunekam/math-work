"""Finite audits of the triangular-capacity and prime-factor arguments."""
import json
from math import gcd, isqrt, lcm, prod


def divisors(n):
    return sorted({v for d in range(1, isqrt(n)+1) if n % d == 0 for v in (d, n//d)})


def capacity(t):
    return min((d+2*t//d-1)//2 for d in divisors(t) if d % 2)


def first_collision(t):
    seen = set()
    for k in range(1, t+2):
        residue = (k*(k-1)//2) % t
        if residue in seen:
            return k-1
        seen.add(residue)
    raise AssertionError(t)


def factors(n):
    ret = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            ret[d] = ret.get(d,0)+1
            n //= d
        d = 3 if d == 2 else d+2
    if n>1:
        ret[n] = 1
    return ret


def oddpart(n):
    return n//(n & -n)


def order_at_prime(c,p):
    t=p-1
    for q,e in factors(t).items():
        for _ in range(e):
            if pow(c,t//q,p)!=1: break
            t//=q
    return t


def main():
    for t in range(1,4097):
        assert capacity(t)==first_collision(t)
    two_power_families = 0
    small_components = set()
    for m in range(3,100001,2):
        fs=factors(m)
        if len(fs)<2: continue
        phis={p**e:p**(e-1)*(p-1) for p,e in fs.items()}
        lam=lcm(*phis.values())
        index=prod(phis.values())//lam
        assert index>=2**(len(fs)-1)
        if len(fs)!=2 or index!=2 or oddpart(lam)!=3 or lam%4: continue
        small,large=sorted(phis,key=lambda q:(phis[q] & -phis[q]))
        assert phis[small] in [2,6] and small in [3,7,9]
        if small in [7,9]:
            assert phis[large]==large-1 and oddpart(large-1)==1
        small_components.add(small)
        two_power_families+=1
    tested_prime_ranks=0
    tested_signs=0
    for p in range(5,50001,2):
        if factors(p)!={p:1} or oddpart(p-1) not in [1,3,5,7]: continue
        for c in [3,5,11,13,19,21,27,29]:
            if gcd(c,p)!=1: continue
            t=order_at_prime(c,p)
            part=t & -t
            d=t//part
            if 2*part>d*d:
                assert capacity(t)==part+(d-1)//2
                tested_prime_ranks+=1
            if part>=4:
                assert (order_at_prime(-c,p)&-order_at_prime(-c,p))==part
                assert (order_at_prime(c**3,p)&-order_at_prime(c**3,p))==part
                tested_signs+=1
    assert small_components=={3,7,9}
    print(json.dumps({'triangular_orders_checked':4096,'independent_method':'first repeated triangular residue',
        'odd_composite_bound':100000,'two_prime_power_examples':two_power_families,
        'observed_small_components':sorted(small_components),'prime_capacity_cases':tested_prime_ranks,
        'sign_and_odd_power_checks':tested_signs,'original_root_verdict':None},indent=2))
if __name__=='__main__':
    main()
