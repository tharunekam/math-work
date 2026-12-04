from fractions import Fraction as F
from math import gcd, prod

# Deliberately dependent synthetic masks: not a finite Sun interval search.
blocks = (9, 25, 7)
qs = (3, 5, 7)
loss = (F(4,9), F(7,25), F(2,7))
rho = [1-x for x in loss]
L = prod(blocks)
B = 2*L
checks = 0
for seed in range(4):
    masses = {}
    for x in range(9):
        A = [a for a in range(9) if a%3 != seed%3 and a != (seed+4)%9]
        assert len(A)>=9*rho[0]
        if x not in A: continue
        C = [a for a in range(25) if a%5 != (x+seed)%5 and a not in ((2*x+seed)%25,(3*x+1)%25)]
        assert len(C)>=25*rho[1]
        for y in C:
            E = [a for a in range(7) if a not in ((x+y+seed)%7,(2*x+y+1)%7)]
            assert len(E)>=7*rho[2]
            for z in E:
                t = sum(a*(L//m)*pow(L//m,-1,m) for a,m in zip((x,y,z),blocks))%L
                assert t not in masses
                masses[t] = F(1,len(A)*len(C)*len(E))
                assert masses[t] <= 1/(L*prod(rho))
                checks += 1
    assert sum(masses.values())==1
    # Exact projection to each divisor of the full CRT period.
    for g in range(1,L+1):
        if L%g: continue
        factor = prod(1/r for q,r in zip(qs,rho) if g%q==0)
        buckets = [F(0)]*g
        for t,w in masses.items(): buckets[t%g] += w
        for w in buckets:
            assert w <= factor/g
            checks += 1
    # Actual lifts to a finite interval, including moduli not dividing L.
    for h in range(1,41):
        g = gcd(h,L)
        factor = prod(1/r for q,r in zip(qs,rho) if h%q==0)
        buckets = [F(0)]*h
        for t,w in masses.items():
            for b in range(t,B,L): buckets[b%h] += w/2
        for w in buckets:
            assert w <= factor*(F(1,h)+F(L,g*B))
            checks += 1
print('Dependent prime-power mask and finite-lift exact checks:', checks)
# Prime-square-order existence ingredient: exact cyclotomic parity and q nondivisibility.
cyclo = 0
for q in (3,7,11,19,23,31,43,59,67,71,79,83,103,107,127):
    A = (-3)**q
    phi = sum(A**i for i in range(q))
    assert phi > 0 and phi%4==3 and phi%q!=0
    assert (A-1)*phi == (-3)**(q*q)-1
    cyclo += 1
print('Exact prime-square cyclotomic identities:', cyclo)
print('PASS (local ingredients only; no pointwise norm-support or Lean claim)')
