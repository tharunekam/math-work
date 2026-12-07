from math import gcd, isqrt
import json

def primes_below(limit):
    sieve = bytearray([1]) * limit
    sieve[0:2] = bytes(2)
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            sieve[p*p:limit:p] = bytes((limit - 1 - p*p)//p + 1)
    return [n for n in range(2, limit) if sieve[n]]

def width(n):
    return 10**len(str(n))

def two_primes():
    primes = primes_below(2200)
    terminal = [(q,b,q**b) for q in primes for b in range(2,16)
                if q**b < 11*width(q)*width(b)]
    counts = dict(repeated=0, prefixes=0, orbit=0, fixed=[], families=[])
    for p in primes:
        for a in range(1,16):
            f, c = p**a, int(f'{p}{a}')
            for q,b,qpow in terminal:
                if q <= p:
                    continue
                counts['repeated'] += 1
                if f*qpow == int(f'{p}{a}{q}{b}'):
                    counts['fixed'].append([p,a,q,b])
            d = f - 10
            if not 10*c < d <= 100*c or gcd(d,10) != 1:
                continue
            counts['prefixes'] += 1
            initial = value = 10*c % d
            length = 0
            matches = []
            while True:
                value = 10*value % d
                length += 1
                if value == d-1:
                    matches.append(length)
                if value == initial:
                    break
            counts['orbit'] += length
            if matches:
                assert len(matches) == 1 and gcd(c,d) == 1
                counts['families'].append([p,a,f,c,d,matches[0],length])
    return counts

def three_primes_forward():
    primes = primes_below(110001)
    is_prime = set(primes)
    hit = []
    widths = [width(a) for a in range(24)]
    rows = linear = linear_hits = nonlinear = 0
    exponents = {}
    for b in range(2,24):
        by_b = 0
        for q in primes:
            if q < 5 or (b%2 == 1 and q < 7):
                continue
            Q = q**b
            final_width = width(q)*widths[b]
            tail = q*widths[b]+b
            if Q >= 1100*final_width:
                continue
            by_b += 1
            rows += 1
            for e in range(1,24):
                if e == 1 and b%2 == 0:
                    for wr in (10**i for i in range(1,len(str(q))+1)):
                        if wr//10 >= q:
                            continue
                        for a in range(1,24):
                            den = 2**a*Q - 10*final_width
                            if den <= 0:
                                continue
                            num = (int(f'2{a}')*wr*10 + 1)*final_width + tail
                            linear += 1
                            r, rem = divmod(num,den)
                            if rem == 0 and 2 < r < q and width(r) == wr and r in is_prime:
                                assert 2**a*r*Q == int(f'2{a}{r}1{q}{b}')
                                linear_hits += 1
                                hit.append([2,a,r,e,q,b])
                    continue
                for r in primes:
                    if r <= 2:
                        continue
                    if r >= q:
                        break
                    rp = r**e
                    if rp*Q >= 110*widths[e]*r*final_width:
                        break
                    mw = width(r)*widths[e]
                    if rp*Q >= 11*mw*final_width:
                        continue
                    for p in primes:
                        if p >= r or (b%2 == 0 and p != 2):
                            break
                        if b%2 == 1 and p == 2:
                            continue
                        for a in range(1,24):
                            head = int(f'{p}{a}')
                            value = p**a*rp*Q
                            if value >= (head+1)*mw*final_width:
                                continue
                            nonlinear += 1
                            if value == int(f'{p}{a}{r}{e}{q}{b}'):
                                hit.append([p,a,r,e,q,b])
        exponents[b] = by_b
    return dict(terminal_rows=rows,linear=linear,linear_hits=linear_hits,nonlinear=nonlinear,
                by_terminal_exponent=exponents,fixed=hit)

def three_primes_reverse():
    # Independent direction. For each possible prefix find the unique possible
    # integer last prime by bisection in the digit interval. 
    primes = primes_below(300000)
    prime_set = set(primes)
    brackets = roots = 0
    fixed = []
    for b in range(2,24):
        wb = width(b)
        for digits in range(1,7):
            W = 10**digits * wb
            start = max(5,10**(digits-1))
            if start**b >= 1500*W:
                continue
            lo, hi = start, min(300000,10**digits)
            while hi-lo > 1:
                m = (lo+hi)//2
                if m**b < 1500*W:
                    lo = m
                else:
                    hi = m
            end = lo
            for r in primes:
                if r < 3:
                    continue
                if r >= end:
                    break
                q0 = max(start,r+1)
                min_power, max_power = q0**b, end**b
                for p in primes:
                    if p >= r or (b%2 == 0 and p != 2):
                        break
                    if b%2 == 1 and p == 2:
                        continue
                    for e in range(1,24):
                        rp = r**e
                        middle_width = width(r)*width(e)
                        if rp*min_power > 15*middle_width*W:
                            continue
                        for a in range(1,24):
                            F, C = p**a*rp, int(f'{p}{a}{r}{e}')
                            target = C*W+b
                            if F*min_power-wb*q0 > target or F*max_power-wb*end < target:
                                continue
                            brackets += 1
                            l,h = q0,end
                            while l<h:
                                m=(l+h)//2
                                if F*m**b-wb*m < target:
                                    l=m+1
                                else:
                                    h=m
                            if F*l**b-wb*l == target:
                                roots += 1
                                if l in prime_set:
                                    assert F*l**b == int(f'{p}{a}{r}{e}{l}{b}')
                                    fixed.append([p,a,r,e,l,b])
    return dict(equations_bracketed=brackets,integer_roots=roots,fixed=fixed)

if __name__ == '__main__':
    result = dict(two=two_primes(), three_forward=three_primes_forward(), three_reverse=three_primes_reverse())
    assert result['two'] == dict(repeated=51615,prefixes=153,orbit=2225278,fixed=[],
        families=[[3,7,2187,37,2177,666,930],[7,4,2401,74,2391,136,199]])
    assert [result['three_forward'][s] for s in ('terminal_rows','linear','linear_hits','nonlinear','fixed')] == [4031,434283,0,15905,[]]
    assert result['three_reverse'] == dict(equations_bracketed=9874,integer_roots=0,fixed=[])
    print(json.dumps(result,sort_keys=True,indent=2))
