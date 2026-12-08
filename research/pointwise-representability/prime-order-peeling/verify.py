from fractions import Fraction as F
from math import isqrt, prod, lcm, ceil

P = 9239

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

def factors(n):
    f = {}
    for q in range(2, isqrt(n)+1):
        while n % q == 0:
            f[q] = f.get(q, 0)+1
            n //= q
    if n > 1:
        f[n] = f.get(n, 0)+1
    return f

def order(p):
    m = (p-1)//2
    for q in factors(m):
        while m % q == 0 and pow(9, m//q, p) == 1:
            m //= q
    assert pow(9, m, p) == 1
    v = 9 % p
    j = 1
    while v != 1:
        v = v*9 % p
        j += 1
    assert j == m and m > 1
    return m

rows = [(p, order(p)) for p in range(7, P+1) if p%4 == 3 and prime(p)]
M = lcm(*(m for p,m in rows))
levels = factors(M) if M < 10**8 else {}
# Factor individual small orders instead of the huge period.
for p,m in rows:
    for q,e in factors(m).items():
        levels[q] = max(levels.get(q,0), e)
assert prod(q**e for q,e in levels.items()) == M
edges = rows[:]
steps = []
while levels:
    opts = [(q,e,sum(m % q**e == 0 for p,m in edges)) for q,e in levels.items()]
    good = [z for z in opts if z[2] < z[0]]
    if not good:
        break
    q,e,k = max(good)
    steps.append((q,e,k))
    edges = [(p,m) for p,m in edges if m % q**e]
    if e == 1:
        del levels[q]
    else:
        levels[q] -= 1
pure = {q: [] for q in levels}
mixed = []
for p,m in edges:
    f = factors(m)
    assert all(e <= levels[q] for q,e in f.items())
    if len(f) == 1:
        pure[next(iter(f))].append(m)
    else:
        mixed.append(f)
L = {q:q**e-sum(q**e//m for m in pure[q]) for q,e in levels.items()}
assert min(L.values()) > 0
penalty = sum((prod((min(F(1),F(q**(levels[q]-e),L[q])) for q,e in f.items()),start=F(1)) for f in mixed),F(0))
assert 1-penalty == F(245,164736)
core = ceil(prod(L.values())*(1-penalty))
R = core*prod(q-k for q,e,k in steps)
assert core > 0 and R <= M
print('cutoff',P,'primes',len(rows),'period',M)
print('core levels',sorted(levels.items()),'core constraints',len(edges),'axis lower bounds',sorted(L.items()))
print('conditional slack',1-penalty,'core survivor lower bound',core)
print('peeled digits',len(steps),'surviving classes at least',R)
print('next inert primes', [p for p in range(P+1,P+200) if p%4==3 and prime(p)][:2])
# Independent accounting: every order is charged exactly once to the core or
# to the last assigned digit, and each charge is no greater than its budget.
assigned = dict(levels)
remaining = {(p,m) for p,m in rows if any(e>assigned.get(q,0) for q,e in factors(m).items())}
assert len(remaining) + len(edges) == len(rows)
for q,e,k in reversed(steps):
    assert assigned.get(q,0) == e-1
    assigned[q] = e
    done = {(p,m) for p,m in remaining if all(v<=assigned.get(u,0) for u,v in factors(m).items())}
    assert len(done) == k and k < q
    remaining -= done
assert not remaining and prod(q**e for q,e in assigned.items()) == M
print('independent reverse charge accounting passed')
