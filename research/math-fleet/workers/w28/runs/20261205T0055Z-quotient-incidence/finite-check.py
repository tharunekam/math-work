# Reproduce the finite checks reported in thin-third-exponent-box.md.
import sympy as s
from math import gcd
tests = accepted = nontrivial = 0
for p in s.primerange(7, 400):
    for ell, r in [(5,7),(5,11),(7,11),(11,13),(17,19),(13,31)]:
        if p in (ell,r):
            continue
        h2 = int(s.ilcm(s.n_order(2,p), s.n_order(ell,p)))
        h = int(s.ilcm(h2, s.n_order(r,p)))
        t = h // h2
        g = int(s.primitive_root(p))
        group = {pow(g, i*(p-1)//h2, p) for i in range(h2)}
        for c in range(1,41):
            possible = pow(r,c,p) in group
            assert possible == (c % t == 0)
            tests += 1
            accepted += possible
            nontrivial += t > 1
print(tests, accepted, nontrivial)
assert (tests, accepted, nontrivial) == (17600,16027,2800)
N = 2_000_000
phi = list(range(N+1))
for p in range(2,N+1):
    if phi[p] == p:
        for n in range(p,N+1,p):
            phi[n] -= phi[n] // p
sol = [m for m in range(1,N+1) if 4*phi[m] == 3*m+1]
print(sol)
assert sol == [1,5,85,21845]
