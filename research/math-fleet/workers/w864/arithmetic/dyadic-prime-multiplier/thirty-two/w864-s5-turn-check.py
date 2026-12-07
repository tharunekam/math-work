"""Prove compositeness by a strong witness or, for tiny inputs, trial division."""
from collections import Counter
from math import isqrt, lcm, gcd
from pathlib import Path


def composite_witness(n):
    if n<4:
        return None
    if n%2==0:
        return 2
    odd=n-1
    while odd%2 == 0:
        odd//=2
    steps=(n-1)//odd
    for base in range(2,min(n,100)):
        value=pow(base,odd,n)
        if value in (1,n-1):
            continue
        power=2
        while power<steps:
            value=value*value%n
            if value==n-1:
                break
            power*=2
        else:
            return base
    return None


def prime_factors(n):
    factors=[]
    divisor=2
    while divisor*divisor<=n:
        while n%divisor==0:
            n//=divisor
            factors.append(divisor)
        divisor=3 if divisor==2 else divisor+2
    if n>1:
        factors.append(n)
    return factors


def main():
    compatible=[]
    for t in range(9,145,8):
        if all(p%4==1 for p in prime_factors(t)) and all(
                p%8 in (1,7) for p in prime_factors(t-8)) and all(
                p%8 in (1,3) for p in prime_factors(t+8)):
            compatible.append(t)
    assert compatible==[25]
    print("compatible_t_from_9_through_144",compatible)
    square=[]
    constant=64*(25**2-64)
    for g in range(1,constant+1):
        h,rem=divmod(constant,g)
        if rem:
            continue
        for num in (g-10,g+10):
            if num<=0 or num%h:
                continue
            ell=isqrt(num//h)
            if h*ell**2==num:
                square.append((g,h,ell))
    assert square==[(374,96,2)]
    print("t25_square_candidates",square)

    counts=Counter()
    unresolved=[]
    for line in Path(__file__).with_name("w864-s5-turn-rows.txt").read_text().splitlines():
        j,a,b,t=map(int,line.split())
        assert t*(16**j-a*b)==b*b+16*a*a and a%2 and b%2
        current,successor=a,-b
        for _ in range(j):
            previous,rem=divmod(t*current-successor,16)
            if rem:
                break
            successor,current=current,previous
        else:
            K,x=current,successor
            if K%16 or K<48:
                continue
            ell=K//16
            if ell%2==0 or composite_witness(ell):
                continue
            y=K*t-x
            if x>y:
                continue
            d,e=1+K*x,1+K*y
            assert d*e==(2*K)**4+1
            if not(composite_witness(d) and composite_witness(e)):
                unresolved.append((j,ell,x,y,d,e))
            counts[j]+=1
    print("depths_with_no_compositeness_witness_for_ell",sorted(counts.items()))
    print("residual_d_or_e_without_compositeness_witness",unresolved)
    assert not unresolved

    exceptional=[]
    for ell in [3,5,7,11,13]:
        for a in range(1,64,2):
            for b in range(a,(4096-1)//a+1,2):
                if a+b!=16*ell**2*(4096-a*b):
                    continue
                K=16*ell
                d,e=1+K*ell*a,1+K*ell*b
                assert d*e==(2*K)**4+1
                primes=[p for p in [d,e] if all(p%q for q in range(2,isqrt(p)+1))]
                exceptional.append((ell,a,b,d,e,primes))
    assert exceptional==[(3,39,105,5617,15121,[15121])]
    print("imprimitive",exceptional)

    prime_values=[]
    exceptional_orders=[]
    for ell in range(2,102):
        if prime_factors(ell)!=[ell]:
            continue
        n=(32*ell)**4+1
        factors=prime_factors(n)
        if factors==[n]:
            prime_values.append(ell)
            continue
        exponent=lcm(*[(p-1)*p**(factors.count(p)-1) for p in set(factors)])
        if gcd(exponent,n-1)!=gcd(exponent,2**20):
            exceptional_orders.append((ell,n,factors,pow(3,n-1,n),pow(3,2**20,n)))
    assert prime_values==[5,11,29,31,61,73,97]
    assert exceptional_orders==[(3,84934657,[41,137,15121],31618012,47736916)]
    print("prime_values_through_ell_101",prime_values)
    print("universal_base_exception_through_ell_101",exceptional_orders)
    print("strict_obstruction_lower_bounds","ell",9**8//16,"p",9**15)



if __name__=="__main__":
    main()
