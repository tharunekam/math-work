"""Independent full-field enumeration at every Frobenius-fixed output in small degrees."""
from collections import Counter
from math import gcd


def mul(a, b, modulus):
    answer = 0
    q = 1 << (modulus.bit_length()-1)
    while b:
        if b & 1:
            answer ^= a
        a <<= 1
        if a & q:
            a ^= modulus
        b >>= 1
    return answer


def field(n):
    q = 1 << n
    if n == 1:
        return [1], [None, 0]
    for modulus in range(q+1, 2*q, 2):
        powers = []
        x = 1
        for _ in range(q-1):
            powers.append(x)
            x = mul(x, 2, modulus)
            if x == 1:
                break
        if len(powers) == q-1 and x == 1:
            assert len(set(powers)) == q-1
            logs = [None]*q
            for i, x in enumerate(powers):
                logs[x] = i
            return powers, logs
    raise AssertionError("no primitive polynomial found")


validated = 0
for n in range(1, 15):
    q = 1 << n
    powers, logarithm = field(n)

    def power(x, d):
        return powers[(d*logarithm[x]) % (q-1)] if x else 0

    for k in range(1, 11):
        d = 1+(1<<k)+(1<<(2*k))
        counts = Counter(power(x,d) ^ power(x^1,d) for x in range(q))
        g = gcd(n, k)
        size, m = 1 << g, n//g
        for b in [0]+[powers[j*((q-1)//(size-1))] for j in range(size-1)]:
            trace, t = 0, b
            for _ in range(g):
                trace ^= t
                t = power(t,2)
            assert t == b and trace in (0,1)
            chi = (-1)**trace
            quad = 2*int(m%2==0 and trace==1)
            prior = 1+(-1)**g*chi if m%3 else size*size+size*chi
            assert counts[b] == prior + quad, (n,k,b,counts[b],prior+quad)
            validated += 1
print(f"{validated} individual fixed-output cardinalities verified, 1<=n<=14, 1<=k<=10")
