"""Independent finite replay of new height-bound ingredients; not a Sun range search."""
from math import gcd, isqrt, sqrt
import cmath

# Exact stationary-phase cancellation: compute the Fourier transform via the
# histogram of phases; the bound check uses complex roots only as a secondary
# numerical diagnostic. Count the stationary base pairs separately, exactly.
stationary_checks = fourier_checks = lift_checks = 0
for p in (3, 5):
    for a in range(1, 5):
        m = p**a
        # Full frequency checks at small levels, selected primitive frequencies
        # at larger levels. Test all unit residuals at the small levels.
        rs = [r for r in range(1, m) if r % p]
        if m > 125:
            rs = rs[:8] + rs[-8:]
        by_r = {r: [] for r in rs}
        for x in range(m):
            for y in range(m):
                r = (x*x + y*y) % m
                if r in by_r:
                    by_r[r].append((x,y))
        if m <= 27:
            fs = [(h,k) for h in range(m) for k in range(m) if h % p or k % p]
        else:
            fs = [(h,k) for h in range(9) for k in range(9) if h % p or k % p]
        roots = [cmath.exp(2j*cmath.pi*z/m) for z in range(m)]
        for r, pairs in by_r.items():
            assert len(pairs) == (p-(-1 if p == 3 else 1))*p**(a-1)
            lift_checks += 1
            for h,k in fs:
                s = sum(roots[(h*x+k*y)%m] for x,y in pairs)
                assert abs(s) <= 2*p**((a+1)//2)+1e-7
                fourier_checks += 1
                if a >= 2:
                    q = p**(a//2)
                    stationary = {(x%q,y%q) for x,y in pairs
                                  if (h*y-k*x)%q == 0}
                    assert len(stationary) <= 2
                    stationary_checks += 1

# Exact convolution identity via counts of pairs in congruence classes.
weight_checks = 0
for e in range(1, 5):
    for f in range(1, 4):
        m = 3**e*5**f
        hs = sorted({1,2,3,m//7,m//3,m//2})
        for H in hs:
            for i in range(e+1):
                for j in range(f+1):
                    Q = m//(3**i*5**j)
                    counts = [0]*Q
                    for z in range(H):
                        counts[z%Q] += 1
                    r = H%Q
                    numerator = Q*sum(c*c for c in counts)-H*H
                    assert numerator == r*(Q-r)
                    assert 0 <= numerator <= Q*H
                    weight_checks += 1

# Test CRT construction for many wraps, without searching any Sun inputs.
def inert_primes(k):
    out=[]
    q=7
    while len(out)<k:
        if all(q%d for d in range(2,isqrt(q)+1)):
            out.append(q)
        q+=4
    return out

def crt(a,mod,b,q):
    return a+mod*((b-a)*pow(mod,-1,q)%q), mod*q

crt_checks=0
for J in (1,2,4,8,16,32):
    primes=inert_primes(J+1)
    P=15
    for q in primes:P*=q*q
    M=15
    while M<8*P:M*=15
    R,mod=1,15
    for j,q in enumerate(primes):
        R,mod=crt(R,mod,(q-j*M)%(q*q),q*q)
    R+=max(0, (M//4-R+P-1)//P)*P
    assert M//4<=R<=M//2 and gcd(R,15)==1
    for j,q in enumerate(primes):
        assert (R+j*M)%(q*q)==q
        crt_checks+=1
print('unit norm fiber counts:',lift_checks)
print('primitive Fourier numerical diagnostics:',fourier_checks)
print('exact stationary-base bounds:',stationary_checks)
print('exact convolution alias identities:',weight_checks)
print('exact CRT wrap obstructions:',crt_checks)

# Actual hard progression and several fixed allowed shifts, all low wraps.
family_checks = 0
for K,J in ((1,0),(1,8),(2,3),(4,5),(8,2)):
    shifts = [9**b+25 for b in range(1,K+1)]
    primes = inert_primes(K*(J+1))
    P = 120
    for q in primes:P*=q*q
    M = 15
    while M <= max(12*P,8*max(shifts)):M*=15
    n,mod = 15,120
    for i,s in enumerate(shifts):
        for j in range(J+1):
            q=primes[i*(J+1)+j]
            n,mod=crt(n,mod,(s-j*M+q)%(q*q),q*q)
    n += ((M+3)//4-n+P-1)//P*P
    assert 4*n>=M and 3*n<=M and n%120==15
    for i,s in enumerate(shifts):
        assert gcd(n-s,15)==1 and 8*(n-s)>=M
        for j in range(J+1):
            q=primes[i*(J+1)+j]
            assert (n-s+j*M)%(q*q)==q
            family_checks+=1
print('exact hard-progression family wrap obstructions:',family_checks)
