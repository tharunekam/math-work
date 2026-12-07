"""Replay the fourth-moment construction with actual unordered integer triples."""

from collections import Counter
from itertools import combinations_with_replacement


def prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    odd, power = n - 1, 0
    while odd % 2 == 0:
        odd //= 2
        power += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if not a % n:
            continue
        x = pow(a, odd, n)
        if x in (1, n-1):
            continue
        for _ in range(power-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return False
    return True


def next_prime(n):
    p = n+1
    while not prime(p):
        p += 1
    return p


def verified(row):
    labels = set()
    for terms in combinations_with_replacement(sorted(row), 3):
        s = sum(terms)
        assert s not in labels, terms
        labels.add(s)
    return len(labels)


def stage(p, sample=None):
    assert prime(p)
    c, B = 5*p//6, 1 << (16*p-1).bit_length()
    middle = 2*c-p
    hi = p//50
    early_range = range(p//100+1)
    central_range = range((middle-hi+1)//2, (middle+hi)//2+1)
    def choose(s):
        if not sample or len(s) <= sample:
            return list(s)
        return sorted({s[i*(len(s)-1)//(sample-1)] for i in range(sample)})
    early = choose(early_range)
    central = set(choose(central_range))
    central |= {middle-x for x in central}
    xs = sorted(set(early) | central)
    encode = lambda x: 4*p + pow(x-c, 4, p) + B*pow(x-c, 2, p) + B*B*x
    ys = [encode(x) for x in xs]
    assert ys == sorted(set(ys))
    M = B**2
    for x in central:
        mate = middle-x
        assert mate in central and encode(x)-encode(mate) == M*(x-mate)
    if not sample:
        positive = {abs(2*x-middle) for x in central}
        assert positive == set(range(1,hi+1,2))
    return ys, len(central), M



def split_stage(p, M):
    """Audit split top digits including every claimed paired displacement."""
    B, c = 16*p, 5*p//6
    C = B*B
    assert 1 <= M <= C*p//50
    K = ((8*C+M-1)//M)*M
    r = (K//(4*C)-1)//2*2+1
    assert K <= 12*C*r and 4*C*r <= K and 200*r <= p
    middle = 2*c-p
    hi = p//50
    central = range((middle-hi+1)//2, (middle+hi)//2+1)
    def label(x):
        return (4*p+pow(x-c,4,p)+B*pow(x-c,2,p)
                + C*(x%r)+K*(x//r))
    z_lo = (400*p-9*p+3599)//3600
    z_hi = (400*p+9*p)//3600
    mirror = range(z_lo,z_hi+1)
    xs = sorted(set(range(p//100+1)) | set(central)
                | {c+z for z in mirror} | {c-z for z in mirror})
    row = [label(x) for x in xs]
    assert row == sorted(set(row))
    count = 0
    for j in range(1, p//(50*r)+1, 2):
        lo = (middle-r*j)//2
        assert 2*lo == middle-r*j and lo in central and lo+r*j in central
        assert label(lo+r*j)-label(lo) == K*j
        count += 2
    for d in range(1,p//(1000*r)+1):
        zs = [z for z in mirror if z%(r*d)==0]
        assert len(zs) >= p//(200*r*d)-1
        assert all((label(c+z)-label(c-z))%(d*K)==0 for z in zs)
    fibres = Counter(a%M for a in row)
    assert sum(v for v in fibres.values() if v>1) >= count
    return count, verified([0,1,4,13,40]+row)

if __name__ == "__main__":
    counts = []
    for p in (1009, 1237, 2003, 4093):
        block, central, M = stage(p)
        F = [0, 1, 4, 13, 40]
        assert 20*max(F) < p
        total = verified(F+block)
        fibres = Counter(x % M for x in block)
        assert sum(v for v in fibres.values() if v >= 2) >= central
        counts.append((p,len(block),central,total))
    first = stage(1009)[0] + [1]
    p = next_prime(20*max(first))
    second, central, M = stage(p,33)
    total = verified(first+second)
    print('full stages (prime, fresh sites, twins, checked triples):',counts)
    print('two consecutive stages, second sampled:',p,len(first),len(second),total)

    trials = 0
    audited = 0
    for p in (1009,2003,4093):
        C = (16*p)**2
        for M in (1, p, next_prime(p*p), 8*C-1, 8*C, 13*C+1, C*p//50):
            twins, total = split_stage(p,M)
            assert twins > 0
            trials += 1
            audited += total
    print('prescribed moduli, checked triples:',trials,audited)
