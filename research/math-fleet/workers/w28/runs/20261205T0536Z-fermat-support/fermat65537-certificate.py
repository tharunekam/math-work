"""Exact exclusion of support {2,65537,r} in 4 phi(m) = 3m+1."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt

F = 65537
SCALE = 10**19


def prime(n):
    return n > 1 and all(n % q for q in range(2, isqrt(n)+1))


def ceiling(n, d):
    return (n+d-1)//d


def bounds_on_r():
    pure = Q(2*F+1, 3*(F*F-1))
    for a, divisor in ((1,5),(3,17),(5,5),(7,7)):
        assert (1+2**a*F) % divisor == 0 and divisor < 1+2**a*F
        pure -= Q(1, 2**a*F)
    for r, mod_one in ((44000,False), (22000,True)):
        mixed = (Q(F*(F+2),3*(F*F-1)*(r-1)) if mod_one
                 else Q(2*F,3*(F-1)*(r-1)))
        surplus = Q(F,F-1)*(Q(1,F)-pure-mixed)-Q(1,8*F*r-1)
        assert surplus > 0


TRIAL = tuple(q for q in range(3,164,2) if prime(q))


def possible_prime(n):
    # Every genuine prime passes; an occasional composite enlarges the candidate pool.
    for q in TRIAL:
        if n%q == 0:
            return n == q
    return pow(2,n-1,n) == 1


def prefixes(r, cutoff, branch_limit, first_only=True):
    mass = ceiling(SCALE*F*r, (F-1)*(r-1))
    candidates = []
    r_power = 1
    while 2*r_power <= cutoff:
        oddpart = r_power
        while 2*oddpart <= cutoff:
            d = 2*oddpart
            while d <= cutoff:
                mass -= SCALE//d
                p = d+1
                if p not in (3,F,r) and possible_prime(p):
                    if p <= branch_limit:
                        candidates.append(p)
                    else:
                        mass += ceiling(SCALE,p)
                d *= 2
            oddpart *= F
        r_power *= r
    candidates.sort()
    assert len(candidates) == len(set(candidates)) and mass >= 0
    remaining = [mass]
    for p in reversed(candidates):
        remaining.append(remaining[-1]+ceiling(SCALE,p))
    remaining.reverse()
    small_m = ceiling(8*F*r-1,3)
    leaves = []
    nodes = 0

    def search(i, A, D, selected):
        nonlocal nodes
        nodes += 1
        M = max(small_m,D)
        if 4*A <= 3*D or 4*M*A*(SCALE-remaining[i]) > (3*M+1)*D*SCALE:
            return False
        if i == len(candidates):
            leaves.append(selected)
            return True
        p = candidates[i]
        skip = search(i+1,A,D,selected)
        if skip and first_only:
            return True
        take = search(i+1,A*(p-1),D*p,selected+(p,))
        return skip or take

    search(0,1,1,())
    return leaves, nodes


def modular_contradiction():
    rows = [(5,2,(1,1,1)), (17,3,(14,14,11)),
            (114689,3,(68922,104749,9940)), (268913,3,(195602,17760,193104)),
            (614657,3,(91568,443805,47360))]
    residue = list(product(range(28),repeat=3))
    counts = []
    for p,g,logs in rows:
        assert prime(p)
        k = p-1
        for q in (2,7):
            if k % q == 0:
                assert pow(g,(p-1)//q,p) != 1
            while k % q == 0:
                k //= q
        assert k == 1
        assert tuple(pow(g,v,p) for v in logs) == tuple(v%p for v in (2,F,7))
        modulus = gcd(p-1,28)
        a,b,c = logs
        residue = [(t,e,f) for t,e,f in residue if (a*t+b*e+c*f)%modulus == 0]
        counts.append(len(residue))
    assert residue == [(0,0,0)]
    print("residue counts modulo 28",counts)


def main():
    bounds_on_r()
    candidates = [r for r in range(5,44000,2)
                  if (r%3 != 1 or r < 22000) and prime(r)]
    first = []
    total = 0
    for r in candidates:
        leaves, nodes = prefixes(r,10**10,2_000_000)
        total += nodes
        if leaves:
            first.append(r)
    assert len(candidates) == 3523
    assert first == [7,16447,16603,32771,32789,33191,35111]
    print("first pass",len(candidates),"prime bases",total,"nodes; residual",first)

    fine_nodes = 0
    for r in first[1:]:
        leaves, nodes = prefixes(r,10**15,10**14)
        assert not leaves
        fine_nodes += nodes
    print("larger residuals",fine_nodes,"nodes, zero leaves")

    leaves, nodes = prefixes(7,10**15,10**7, first_only=False)
    assert set(leaves) == {
        (5,17,257,114689,268913,614657,1075649,7340033,9834497),
        (5,17,257,114689,268913,614657,917519,9834497),
    }
    print("r=7",nodes,"nodes, remaining prefixes",leaves)
    assert all(29 not in row for row in leaves)
    assert all({5,17,114689,268913,614657} <= set(row) for row in leaves)
    modular_contradiction()
    print("No positive integer satisfies the equation on any of these supports.")


if __name__ == "__main__":
    main()
