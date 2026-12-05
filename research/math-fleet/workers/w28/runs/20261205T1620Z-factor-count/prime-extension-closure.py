"""Certify the complete graph of one- and two-prime extensions from m=1.

Run with Python 3.8 or newer. All arithmetic and checks use the standard library.
"""

from collections import deque
from math import gcd, prod


# A generator modulo each proposed prime. The verifier reconstructs the full
# factorization of p-1 using the smaller primes already proved in this table.
GENERATORS = {
    3: 2, 5: 2, 7: 3, 11: 2, 13: 2, 17: 3, 19: 2, 23: 5, 29: 2,
    37: 2, 43: 3, 47: 5, 67: 2, 97: 5, 109: 6, 137: 3, 173: 2,
    193: 5, 229: 6, 241: 7, 257: 3, 331: 3, 353: 3, 577: 5,
    673: 5, 751: 3, 929: 3, 1103: 5, 1721: 3, 65537: 3,
    115903: 3, 132361: 7, 180097: 10, 1643501: 2, 2584943: 5,
    3287003: 2, 22253377: 5, 83623937: 3, 579535339: 34,
    953230871: 13, 30802180789: 2, 30280941915943441: 11,
    18446744069414584321: 7,
}

# Distinct prime factors of K=A^2-A+1, keyed by parent m. All seven K are
# squarefree. Both this fact and the completeness of the lists are checked.
K_FACTORS = {
    1: (13,),
    5: (241,),
    85: (97, 673),
    21845: (193, 22253377),
    1431655765: (18446744069414584321,),
    27874645: (67, 180097, 579535339),
    2330987557377365: (13, 37, 109, 30802180789, 30280941915943441),
}


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_primes():
    proved = {2}
    for n, a in sorted(GENERATORS.items()):
        remainder = n - 1
        factors = []
        for q in sorted(proved):
            if remainder % q == 0:
                factors.append(q)
                while remainder % q == 0:
                    remainder //= q
        require(remainder == 1, f"incomplete factorization of {n}-1")
        require(1 < a < n and pow(a, n - 1, n) == 1, f"bad generator for {n}")
        for q in factors:
            require(pow(a, (n - 1) // q, n) != 1, f"order too small modulo {n}")
        proved.add(n)
    return proved


def candidates(m, proved):
    a = 3 * m + 1
    k = a * a - a + 1
    primes = K_FACTORS[m]
    require(len(set(primes)) == len(primes) and set(primes) <= proved,
            f"unverified factors of K at {m}")
    require(prod(primes) == k, f"incomplete factorization of K at {m}")
    divisors = [1]
    for p in primes:
        divisors += [p * d for d in divisors]
    yield (a + 1,)
    for u in sorted(divisors):
        v = k // u
        if u < v:
            yield (a + u, a + v)


def composite_witness(numbers):
    for n in numbers:
        for base in (2, 3):
            residue = pow(base, n - 1, n)
            if 1 < base < n and residue != 1:
                return n, base, residue
    return None


def main():
    proved = verify_primes()
    print(f"Certified {len(proved)} primes including the base case 2.")
    pending = deque([1])
    vertices = {1: ()}
    singles = pairs = edges = rejections = 0
    while pending:
        m = pending.popleft()
        old = vertices[m]
        require(prod(old) == m and len(set(old)) == len(old) and set(old) <= proved,
                f"invalid prime factorization of parent {m}")
        require(4 * prod(p - 1 for p in old) == 3 * m + 1, f"invalid parent {m}")
        require(m in K_FACTORS, f"unresolved parent {m}")
        print(f"m={m}  A={3*m+1}  K factors={K_FACTORS[m]}")
        for new in candidates(m, proved):
            if len(new) == 1:
                singles += 1
            else:
                pairs += 1
            if not set(new) <= proved:
                witness = composite_witness(new)
                require(witness is not None, f"unresolved candidate {new} at {m}")
                n, base, residue = witness
                print(f"  {new} rejected: {base}^({n}-1) mod {n} = {residue}")
                rejections += 1
                continue
            require(gcd(m, prod(new)) == 1 and len(set(new)) == len(new),
                    f"nonfresh factors {new} at {m}")
            child = m * prod(new)
            factors = tuple(sorted(old + new))
            require(4 * prod(p - 1 for p in factors) == 3 * child + 1,
                    f"invalid extension {m} -> {child}")
            print(f"  {new} accepted -> {child}")
            edges += 1
            if child in vertices:
                require(vertices[child] == factors, f"inconsistent paths to {child}")
            else:
                vertices[child] = factors
                pending.append(child)
    require(set(vertices) == set(K_FACTORS), "unused factorization row")
    require(singles + pairs == edges + rejections, "inconsistent candidate count")
    print(f"Vertices: {sorted(vertices)}")
    print(f"Exhausted {singles} single candidates and {pairs} divisor pairs; "
          f"{edges} edges, {rejections} rejected candidates, 0 unresolved.")


if __name__ == "__main__":
    main()
