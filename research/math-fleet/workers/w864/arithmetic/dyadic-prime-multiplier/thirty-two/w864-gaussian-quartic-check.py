"""Exact W864 compound quartic checks using Gaussian Euclidean division."""
from collections import Counter
from itertools import product
from math import isqrt


def prime_factors(value):
    answer = []
    k = 2
    while k*k <= value:
        while value % k == 0:
            value //= k
            answer.append(k)
        k += 1
    if value > 1:
        answer.append(value)
    return answer


def divisors(factors):
    result = {1}
    for p in factors:
        result.update(p*d for d in tuple(result))
    return sorted(result)


def gaussian_remainder(first, second):
    a,b = first
    c,d = second
    norm = c*c + d*d
    q = (2*(a*c+b*d) + norm)//(2*norm)
    r = (2*(b*c-a*d) + norm)//(2*norm)
    return (a-q*c+r*d, b-q*d-r*c)


def gaussian_divisor(k, divisor):
    u,v = (k*k,1), (divisor,0)
    while v != (0,0):
        u,v = v,gaussian_remainder(u,v)
    a,b = u
    normalized = [(r,i) for r,i in ((a,b),(-a,-b),(b,-a),(-b,a))
                  if r % 4 == 1 and i % 4 == 0]
    assert len(normalized) == 1
    a,b = normalized[0]
    assert a*a+b*b == divisor
    assert gaussian_remainder((k*k,1),(a,b)) == (0,0)
    return a,b


def evaluate(s, ell, d):
    k = 2**s * ell
    assert (k**4+1) % d == 0 and d % ell == 1 and d % 16 == 1
    a,b = gaussian_divisor(k,d)
    raw = 2*(a+1) % ell
    symbol = 1 if raw == 0 or pow(raw,(ell-1)//2,ell) == 1 else -1
    supplement = (-1 if ((b//4)*s)%2 else 1)
    expected = (-1 if ((d-1)//16)%2 else 1)
    assert supplement*symbol == expected, (s,ell,d,a,b,symbol)
    return a,b,supplement,symbol,expected


def main():
    small_primes = [p for p in range(3,24,2) if prime_factors(p) == [p]]
    counts = Counter()
    for s,ell in product(range(1,6), small_primes):
        k = 2**s*ell
        for d in divisors(prime_factors(k**4+1)):
            if d % ell == 1:
                a,b,supplement,symbol,result = evaluate(s,ell,d)
                counts[(ell%4, result)] += 1
    print("compound samples by (ell mod 4, sign)", sorted(counts.items()))
    factors = prime_factors(15121)
    assert factors == [15121]
    print("s=5 prime obstruction", 3,15121,evaluate(5,3,15121))
    k = 32*211
    d,e = 1+16*211*15,(k**4+1)//(1+16*211*15)
    assert d*e == k**4+1
    for value in [d,e]:
        print("s=5 composite obstruction", 211,value,prime_factors(value),
              evaluate(5,211,value))

    for p in range(17,10000,16):
        if prime_factors(p) != [p]:
            continue
        pairs = [(isqrt(p-b*b),b) for b in range(4,isqrt(p)+1,4)
                 if isqrt(p-b*b)**2+b*b == p]
        assert len(pairs) == 1
        a,b = pairs[0]
        if a % 4 != 1:
            a = -a
        assert pow(2,(p-1)//4,p) == (1 if b%8==0 else p-1)
        for ell in set(prime_factors(p-1))-{2}:
            raw = 2*(a+1) % ell
            sign = 1 if raw==0 or pow(raw,(ell-1)//2,ell)==1 else -1
            assert pow(ell,(p-1)//4,p) == sign % p
    print("independent prime character check through 10000 passed")


if __name__ == "__main__":
    main()
