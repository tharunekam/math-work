from math import isqrt

def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))

def orbit(n):
    residue = 1
    order = odd_count = 0
    while True:
        odd_count += residue % 2
        order += 1
        residue = (2 * residue) % n
        if residue == 1:
            return order, odd_count

def valuation(n, p):
    s = 0
    while n % p == 0:
        n //= p
        s += 1
    return s

def check():
    cases = {(1093, 2), (1093, 3), (3511, 2), (3511, 3)}
    for p in range(3, 500, 2):
        if is_prime(p):
            e = 2
            while p**e <= 10**6:
                cases.add((p, e))
                e += 1
    full = 0
    for p, e in sorted(cases):
        assert is_prime(p)
        n = p**e
        d = orbit(p)[0]
        s = valuation(2**d - 1, p)
        order, odd_count = orbit(n)
        assert order == d * p**max(e - s, 0)
        if e >= 2*s:
            r, m = p**s, p**(e-s)
            rd, rc = orbit(r)
            assert 2*odd_count == (m-1)*rd + 2*rc
            full += 1
        q, rem = divmod(n - 1, odd_count)
        assert rem or q < 2 or (q & (q - 1))
    print(f"checked {len(cases)} proper prime powers, {full} full-lift cases")
    for p in (1093, 3511):
        print(f"{p} squared: order, odd count = {orbit(p*p)}")

if __name__ == "__main__":
    check()
