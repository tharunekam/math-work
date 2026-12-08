# Independent finite-certificate audit and exact 29-adic refinement

Scope: support for the existing W9061600 Mordell-82 leaf, not a new claim or filing.
Candidate 6bea58c9c59322756fb694bb3c786679f42a604c, blob 96ebdbd4f3515413ec0be30950cc1d1298ba0ecb. Stock run 47974183775 is still pending its kernel verdict. This independent arithmetic audit is NOT a Lean receipt. No candidate bytes changed.

## Exact valuation theorem

In the integral order Z[t]/(t³+3t−18), let c denote the t² coordinate, and let g be either of the reciprocal norm-one units (-71,7,11) and (9577,2675,1193) in the basis 1,t,t². For every positive integer n,

    v_29(c(g^n)) = 0                 if 24 does not divide n,
                 = 1 + v_29(n/24)    otherwise.

This strengthens the nonvanishing statement used by the candidate. The two units have 24th powers congruent to (407,348,203) and (436,493,638) modulo 841 respectively. Thus g^24 = 1+29x with c(x) congruent to 7 or 22 modulo 29. For the other 23 residues of the exponent modulo 24 the t² coordinate is nonzero modulo 29; this follows from multiplying the stated units modulo 29, starting at (1,0,0).

If n is not divisible by 24, reducing g^n modulo 29 gives the corresponding nonzero coordinate. Otherwise put m=n/24=29^a b with 29 not dividing b. Inductively (1+29x)^(29^a)=1+29^(a+1)x_a, with x_a congruent to x modulo 29 coordinatewise: in expanding (1+29^k y)^29, the first term is 29^(k+1)y and every term of degree at least two is divisible by 29^(k+2), for k>=1. This uses primality of 29 for degrees 2 through 28 and 29k>=k+2 for the last term. Raise to b: modulo 29^(a+2), the expansion is 1+29^(a+1)b x_a. The t² coordinate of 1 vanishes and c(b x_a) is nonzero modulo 29. This proves the stated exact valuation, with no infinite search or p-adic completeness assumption.

Independent modular recurrence checked both units at every n=1..100000, modulo 29^5. Counts by exact valuation: 0:191668, 1:8046, 2:278, 3:8. All 200000 comparisons passed.

## Finite certificate audit and compressed quadratic proof

The cubic norm-one window has 25*17*51=21675 triples: c in [-12,12], b=2c+k with k in [-8,8], a=5c+b+l with l in [-25,25]. Exactly (1,0,0) has norm one. The quadratic box has 16 eligible (A,b) pairs, after A !=0, |A|<=9, 2|b|<=|A|, and A divides b²−82. Each has 13*123=1599 possible (k,h) pairs, totaling 25584 checks. Only A=±1 survives both the norm and the two divisibility constraints. For |A|=9 each sign of b admits six norm pairs, none satisfying both divisibility conditions.

For future kernel performance if needed, the quadratic box can be shortened mathematically, without changing the target:

* |A|=3 or 6: the required norm h²−82k²=±27 or ±216 is impossible modulo 41. The residues 27,14,11,30 are all nonsquares modulo 41.
* |A|=2: there is no integral element of norm ±8. For |k|>=1, the norm bound gives 8|k|<|h|<10|k| (since 82−8=74>64 and 82+8=90<100). One of multiplication by 9+sqrt(82) or 9−sqrt(82) strictly decreases |k|, preserving absolute norm. Induction reaches k=0, where h²=8 is impossible.
* |A|=9: b=±1. With |k|<=6 the only norm possibilities h²−82k²=±729 are (h,k)=(±27,0) or (±3,±3). This is a check of 14 square tests for k=0..6 and both signs. The imaginary-coordinate divisibility alone is 729 | 85h+247bk. For the first pair the absolute value is 2295, not divisible by 729; for the second it is 996 or 486, neither divisible by 729. This discharges all nonunit cases.

## Reproduce (Python 3, exact integers)

```python
from itertools import product
from math import isqrt

def norm(a,b,c):
    return a**3-6*a*a*c+3*a*b*b-54*a*b*c+9*a*c*c+18*b**3+54*b*c*c+324*c**3

hits=[]
for c,k,l in product(range(-12,13),range(-8,9),range(-25,26)):
    b=2*c+k; a=5*c+b+l
    if norm(a,b,c)==1: hits.append((a,b,c))
assert hits==[(1,0,0)]

rows=[]
for A,b in product(range(-9,10),range(-4,5)):
    if not A or 2*abs(b)>abs(A) or (b*b-82)%A: continue
    nh=dh=0
    for k,h in product(range(-6,7),range(-61,62)):
        if abs(h*h-82*k*k)!=abs(A**3): continue
        nh+=1
        r=h*(b**3+246*b)+82*k*(3*b*b+82)
        i=h*(3*b*b+82)+k*(b**3+246*b)
        if r%A**3==i%A**3==0: dh+=1
    rows.append((A,b,nh,dh))
assert len(rows)==16
assert all((abs(A)==1)==(dh>0) for A,b,nh,dh in rows)
assert not ({27,14,11,30}&{x*x%41 for x in range(41)})
assert [(k,s,isqrt(82*k*k+s*729)) for k in range(7) for s in [-1,1]
        if 82*k*k+s*729>=0 and isqrt(82*k*k+s*729)**2==82*k*k+s*729]==[(0,1,27),(3,-1,3)]

def mul(x,y,m):
    a,b,c=x; d,e,f=y
    return tuple(z%m for z in (a*d+18*(b*f+c*e),a*e+b*d-3*(b*f+c*e)+18*c*f,a*f+b*e+c*d-3*c*f))

def val(n):
    assert n
    k=0
    while n%29==0: n//=29; k+=1
    return k

hist={}
digits=[]
for g in [(-71,7,11),(9577,2675,1193)]:
    p=(1,0,0)
    for n in range(1,100001):
        p=mul(p,g,29**5)
        if n==24: digits.append(tuple(x%841 for x in p))
        a=val(p[2]); e=0 if n%24 else 1+val(n//24)
        assert a==e
        hist[a]=hist.get(a,0)+1
assert digits==[(407,348,203),(436,493,638)]
assert hist=={0:191668,1:8046,2:278,3:8}
print(rows,hist)
```

The current stock candidate already contains a proof of the weaker nonvanishing conclusion; this audit supplies an independent stronger invariant and a small fallback for a possible finite-box timeout. Keep the original source and official acceptance gates unchanged until the actual runner returns.
