from math import gcd, isqrt
import json
W = 360360

def tau(n):
    ans, p = 1, 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        ans *= e+1
        p += 1
    return ans * (2 if n > 1 else 1)

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

J = [j for j in range(1,4*tau(W)-2) if 4*tau(gcd(W,j)) > j+2]
assert J == [1,2,3,4,5,6,8,9,10,12,18,20,24]
tight = [j for j in range(1,4*tau(W)-1) if 4*tau(gcd(W,j)) == j+2]
assert tight == [14,30]
fixed = []
for q,B,k in [(3,10,1),(5,6,3)]:
    count = wheel_count = 0
    for ell in range(17,10001):
        if not prime(ell): continue
        r = q*B**(ell-1)
        n = r+2*(ell*ell-1)
        m = n-k
        assert m % ell == 0 and m > ell*ell
        if n%W == 0:
            wheel_count += 1
            ds = [1,ell] if q==3 else [1,3,ell]
            packed = ds+[m//d for d in ds]
            assert len(set(packed)) == len(packed) > k+2
            assert all(m%d==0 for d in packed)
        count += 1
    fixed.append([q,B,count,wheel_count])
assert all((a+2*a*a-2)%5 for a in range(1,5))
rows=[]
for ell in [17,37,73,107,163]:
    assert prime(ell)
    k=2*(ell*ell-1)
    if k%9 or gcd(k,5005)!=1: continue
    allowed=[a for a in range(1,ell) if all((a-2-j)%ell for j in J)]
    rejected=0
    for a in range(1,ell):
        nres=next(t*W for t in range(ell) if (t*W-a+2)%ell==0)
        failed=[j for j in range(1,4*tau(W)-2) if 2*tau(gcd(nres-j,W*ell))>j+2]
        assert (not failed)==(a in allowed)
        if failed: rejected+=1
    # Certify an actual prime q for each locally allowed residue a.
    b=(-k*pow(pow(6,ell-1,5005),-1,5005))%5005
    qs=[]
    for a in allowed:
        q=next(b+5005*t for t in range(ell) if (b+5005*t)%ell==a)
        while q<=13 or not prime(q): q+=5005*ell
        assert q!=ell
        n=q*6**(ell-1)+k
        assert n%W==0 and (n+2-q)%ell==0 and n>(24*ell)**2+24
        assert all(2*tau(gcd(n-j,W*ell))<=j+2 for j in range(1,4*tau(W)-2))
        qs.append([a,q])
    rows.append([ell,allowed,rejected,qs])
print(json.dumps({'J':J,'tight':tight,'fixed':fixed,'free':rows},separators=(',',':')))
