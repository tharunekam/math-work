"""Check mixed-radix, height-truncated coefficient transitions and phase isolation."""
from collections import defaultdict
from hashlib import sha256
from math import gcd, isqrt


def powers(base, limit):
    value = 1
    while value <= limit:
        yield value
        value *= base


def tower(base, limit):
    return sorted(u * v for u in powers(4, limit) for v in powers(base, limit // u))


def buckets(values, modulus):
    groups = defaultdict(list)
    for value in values:
        groups[value % modulus].append(value)
    return groups


def direct(n):
    count = 0
    for u in tower(9, n):
        for v in tower(25, n - u):
            residual = n - u - v
            for x in range(isqrt(residual) + 1):
                y_squared = residual - x * x
                count += isqrt(y_squared) ** 2 == y_squared
    return count


def mixed(n, digits):
    if n < 2:
        return 0
    modulus = 1
    states = [(tower(9, n), tower(25, n), 0, 0)]
    for prime in digits:
        next_modulus = modulus * prime
        children = []
        for us, vs, x, y in states:
            for a, u_bucket in buckets(us, next_modulus).items():
                for b, v_bucket in buckets(vs, next_modulus).items():
                    for x_child in range(x, next_modulus, modulus):
                        cost = u_bucket[0] + v_bucket[0] + x_child ** 2
                        if cost > n:
                            continue
                        for y_child in range(y, next_modulus, modulus):
                            if cost + y_child ** 2 > n:
                                continue
                            if (a + b + x_child ** 2 + y_child ** 2 - n) % next_modulus == 0:
                                children.append((u_bucket, v_bucket, x_child, y_child))
        modulus = next_modulus
        states = children
        if modulus > isqrt(n):
            break
    assert modulus > isqrt(n)
    return sum(u + v + x*x + y*y == n
               for us, vs, x, y in states for u in us for v in vs)


def full_unit_fibers():
    checked = 0
    for modulus in (15, 45, 75, 135, 225):
        fibers = defaultdict(list)
        for x in range(modulus):
            for y in range(modulus):
                fibers[(x*x + y*y) % modulus].append((x, y))
        for residue in range(modulus):
            if gcd(residue, modulus) != 1:
                continue
            points = fibers[residue]
            assert len(points) == 16 * modulus // 15
            for prime in (3, 5):
                x, y = points[0]
                for digit in range(prime):
                    target = residue + digit * modulus
                    count = sum(((x+i*modulus)**2 + (y+j*modulus)**2 - target)
                                % (modulus*prime) == 0
                                for i in range(prime) for j in range(prime))
                    assert count == prime
            checked += 1
    return checked


def crt(old, old_modulus, new, new_modulus):
    return old + old_modulus * (((new-old)*pow(old_modulus, -1, new_modulus)) % new_modulus)


def unit_norm_pair(t, p, e):
    x, y = next((x,y) for x in range(p) for y in range(p) if (x*x+y*y-t) % p == 0)
    swapped = x % p == 0
    if swapped:
        x, y = y, x
    modulus = p
    for _ in range(1,e):
        digit = (t-x*x-y*y)//modulus * pow(2*x, -1, p) % p
        x += digit*modulus
        modulus *= p
    assert (x*x+y*y-t) % (p**e) == 0
    return (y,x) if swapped else (x,y)


def inert_primes():
    p = 7
    while True:
        if all(p % d for d in range(3, isqrt(p)+1, 2)):
            yield p
        p += 4


def isolate(bound, e, f):
    offsets = {u*t + v*w for t in powers(9,bound) for w in powers(25,bound)
               for u,v in ((1,1),(4,1),(1,4)) if u*t+v*w<=bound}
    winners = sorted({u+v for u in powers(9,bound) for v in powers(25,bound)
                      if v>1 and u+v<=bound})
    digest = sha256()
    largest = 0
    for winner in winners:
        x, y, modulus = 1, 2, 8
        for p, exp in ((3,e),(5,f)):
            u,v = unit_norm_pair(-winner, p, exp)
            x = crt(x,modulus,u,p**exp)
            y = crt(y,modulus,v,p**exp)
            modulus *= p**exp
        prime_stream = inert_primes()
        obstructions = {}
        for offset in sorted(offsets-{winner}):
            p = next(q for q in prime_stream if (offset-winner) % q)
            u,v = unit_norm_pair(offset+p-winner,p,2)
            x = crt(x,modulus,u,p*p)
            y = crt(y,modulus,v,p*p)
            modulus *= p*p
            obstructions[offset] = p
        x += modulus
        n = winner+x*x+y*y
        assert n % 8 == 7 and n % (3**e*5**f) == 0
        assert n > bound and len(obstructions) == len(offsets)-1
        assert all((n-offset) % (p*p) == p for offset,p in obstructions.items())
        digest.update(f'{winner},{x},{y},{n}\n'.encode('ascii'))
        largest = max(largest, len(str(n)))
    print(f'Unique-offset CRT constructions: B={bound}, M={3**e*5**f}, '
          f'{len(winners)} winners among {len(offsets)} distinct compatible bounded offsets; '
          f'maximum digits={largest}, witness-row sha256={digest.hexdigest()}')


def restricted_progression(limit):
    norm = bytearray((limit+8)//8)
    for x in range(isqrt(limit)+1):
        for y in range(x,isqrt(limit-x*x)+1):
            value=x*x+y*y
            norm[value//8] |= 1 << (value%8)
    support = int.from_bytes(norm, 'little')
    represented = 0
    for u in powers(9,limit):
        for v in powers(25,limit-u):
            if v == 1:
                continue
            for s in (u+v,4*u+v,u+4*v):
                if s <= limit:
                    represented |= support << s
    data = represented.to_bytes((represented.bit_length()+7)//8, 'little')
    progression = range(15,limit+1,120)
    missing = [n for n in progression if not (data[n//8] >> (n%8)) & 1]
    assert missing == [15]
    print(f'd>=1, all three dyadic branches, n=15 (mod 120) through {limit}: '
          f'{len(progression)-len(missing)}/{len(progression)} represented; missing={missing}')


if __name__ == '__main__':
    for n in range(601):
        count = direct(n)
        assert count == mixed(n,(3,5,3,5)) == mixed(n,(5,3,5,3))
    print('Both mixed-radix orders equal direct ordered natural-root counts for all n=0..600.')
    print(f'Checked exact unfiltered cardinalities for {full_unit_fibers()} unit residues; '
          'one sample point per residue passes every permitted child digit in both radices.')
    isolate(2000,2,3)
    restricted_progression(2_000_000)
