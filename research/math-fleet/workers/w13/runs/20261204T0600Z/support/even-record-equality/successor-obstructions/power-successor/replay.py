from math import gcd, isqrt, prod


def factor(n):
    ans = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            ans[d] = ans.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        ans[n] = ans.get(n, 0) + 1
    return ans


def tau(n):
    return prod(a+1 for a in factor(n).values())


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


L = 12252240
m = L//2
e = 19**2 * 23 * 29 * 31
p = 6393083
phi = prod(q**(a-1)*(q-1) for q,a in factor(m).items())
inv = pow(e,-1,phi)
a = pow(-e, inv, m)
assert prime(p) and all(prime(q) for q in [19,23,29,31])
assert gcd(e,m*phi)==1 and p%m==a and pow(p,e,m)==(-e)%m
assert tau(e)==24 and 2**tau(e)>2*e+4
print('example',L,m,e,p,phi,inv,a,pow(p,e,m),tau(e),2**tau(e),2*e+4)
for t in range(7):
    h=e*19**t
    assert tau(h)==8*(3+t)
    assert 2**tau(h)>2*h+4
    assert gcd(h,m*phi)==1
print('explicit_family_checks',7)
# Trial factor small actual power values, not a search over n.
count=0
for b in [3,5,7,11,13]:
    for d in range(1,16,2):
        if b**d > 10**10: continue
        for s in [-1,1]:
            v=b**d+s
            f=factor(v)
            assert prod(q**a for q,a in f.items())==v
            assert all(prime(q) for q in f)
            assert len(f)>=tau(d)
            assert tau(v)>=2**tau(d)
            count+=1
print('actual_factor_checks',count)
# Validate all shifts that could tie/reject for the fixed modulus.
# At L|n, gcd(n-j,L)=gcd(j,L); the cap is 2*tau(L).
ties=[]
for j in range(1,2*tau(L)-1):
    v=2*tau(gcd(j,L))
    assert v<=j+2
    if v==j+2: ties.append(j)
assert ties==[2,4,6]
print('paired_ties',ties,'tested_shifts',2*tau(L)-2)
