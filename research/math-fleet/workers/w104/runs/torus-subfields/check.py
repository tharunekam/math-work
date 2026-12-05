"""Check each classified positive family at the pinned inverse base and combine moduli."""
from functools import reduce
from math import gcd, lcm, prod


def phi(n):
    value = n
    prime = 2
    while prime * prime <= n:
        if n % prime == 0:
            value = value // prime * (prime - 1)
            while n % prime == 0:
                n //= prime
        prime += 1
    return value // n * (n - 1) if n > 1 else value


def positive_classes(e):
    q = 2**e
    order = q*q - 1

    def orbit(d):
        return min((d << i) % order for i in range(2*e))

    classes = {orbit(order-1)}
    for j in range(1, e):
        if gcd(j, 2*e) != 2:
            continue
        for d in (2**j+1, 2**(2*j)-2**j+1):
            classes.add(orbit(d))
            classes.add(orbit(pow(d, -1, order)))
    residues = {(d << j) % (q+1)
                for d in classes for j in range(2*e)
                if (d << j) % (q-1) == q-2}
    assert residues == {1, q}
    return len(classes), sorted(residues)


if __name__ == "__main__":
    degrees = [7, 11, 17, 19]
    for e in degrees:
        size, residues = positive_classes(e)
        assert size == 2*(e-1)+1
        print(f"half_degree={e} positive_classes={size} inverse_base_torus={residues}")
    period = reduce(lcm, degrees, 1)
    moduli = [2**e+1 for e in degrees]
    modulus = reduce(lcm, moduli, 1)
    totient = phi(modulus)
    assert all(gcd(a,b) == 3 for i,a in enumerate(moduli) for b in moduli[i+1:])
    assert period == 24871 and modulus == 672747186518931
    assert totient == 437414032772640
    assert prod(p for p in degrees) == period
    assert all(pow(2, period, m) == m-1 for m in moduli)
    residues = [j for j in range(period)
                if all(pow(2,j,m) in (1,m-1) for m in moduli)]
    assert residues == [0]
    print(f"half_degree={period} full_degree={2*period} modulus={modulus} phi={totient}")
    print(f"accepted_dyadic_indices={residues} unit_proportion=1/{totient//2}")
