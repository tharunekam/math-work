"""Exact finite certificate for shifted primes 1+2^a 7^e."""
from fractions import Fraction as Q
from math import isqrt

P = 10**12
S = 10**36
GAP = Q(1, 2*10**12)


def ceil(x):
    return -(-x.numerator // x.denominator)


def trial_primes(n):
    flags = bytearray([1]) * (n+1)
    flags[:2] = bytes(2)
    for d in range(2, isqrt(n)+1):
        if flags[d]:
            flags[d*d::d] = bytes(1+(n-d*d)//d)
    return [i for i in range(n+1) if flags[i]]


def grid():
    divisors = trial_primes(10000)
    exterior = Q(7, 6)*(Q(1, 2**78) + Q(1, 7**29))
    tail = ceil(S*exterior)
    small = []
    assert 2**79 > P and 2*7**29 > P
    for a in range(1, 79):
        for e in range(29):
            p = 1+2**a*7**e
            if p in (3, 7) or any(q != p and p % q == 0 for q in divisors):
                continue
            if p <= P:
                small.append(p)
            else:
                tail += (S+p-1)//p
    small.sort()
    rem = [0]*(len(small)+1)
    rem[-1] = tail
    for i in range(len(small)-1, -1, -1):
        rem[i] = rem[i+1] + (S+small[i]-1)//small[i]
    return small, rem


def verify(gap_only):
    small, rem = grid()
    nodes = 0
    depth = 0

    def visit(j, numerator, denominator):
        nonlocal nodes, depth
        nodes += 1
        depth = max(depth, j)
        upper = Q(numerator, denominator)
        lower = upper*(1-Q(rem[j], S))
        if gap_only:
            if upper < Q(3,4)-GAP or lower > Q(3,4)+GAP:
                return
        else:
            # Exact completion at the selected squarefree product is tested separately.
            assert not (4*numerator == 3*denominator+1 and (3*denominator+1) % 7 == 0)
            next_prime = small[j] if j < len(small) else P+1
            minimum = denominator * next_prime
            if upper <= Q(3,4) or lower > Q(3*minimum+1, 4*minimum):
                return
        assert j < len(small), "unresolved interval"
        p = small[j]
        visit(j+1, numerator*(p-1), denominator*p)
        visit(j+1, numerator, denominator)

    visit(0, 1, 1)
    return len(small), nodes, depth


if __name__ == "__main__":
    print("unit defect", verify(False))
    print("uniform gap", verify(True))
    F0 = 4*10**12
    assert Q(7, 6*(F0-1)) + Q(1, 4*F0) < GAP
