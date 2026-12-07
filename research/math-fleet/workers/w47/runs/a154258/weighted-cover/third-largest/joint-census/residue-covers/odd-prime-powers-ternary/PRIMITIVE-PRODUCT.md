# An Euler totient bound for the prime support of every Fibonacci pair period

Let π(p) be the order of M=[[1,1],[1,0]] over the field with p elements. For every even T≥2, put P(T)=∏_{p odd prime, π(p)=T}p. Let φ=(1+√5)/2 and write φ_E for Euler’s totient. Then
```
P(T) ≤ (1−1/√5)⁻¹ φ^(φ_E(T)/gcd(2,T/2)) < 2φ^(φ_E(T)/gcd(2,T/2)).
```
All odd-prime pair periods are even by the determinant of M. No splitting or unramified-prime assumption is needed.

## Selecting the associated integer sequence

Write T=2^r n, with n odd. A characteristic of exact period T divides the indicated integer U_n, and cannot divide U_d for any proper divisor d of n.

| r | b | U_d |
|---|---:|---|
| 1 | 1 | L_d |
| 2 | 1 | F_d |
| ≥3 | 2^(r−2) | L_(bd) |

Here F and L are the Fibonacci and Lucas sequences. The trace of M^j equals L_j and its off-diagonal entry equals F_j. For r=1, M^n is an involution of determinant −1 in odd characteristic. Its two eigenvalues are 1 and −1, so its trace is zero. Conversely, if L_d vanishes for odd d, Cayley–Hamilton gives M^(2d)=I.

For r≥2, M^(T/2) is a nonidentity involution of determinant 1. Over an odd field it must be −I. If r=2, M^n squares to −I and has determinant −1. A nonscalar 2×2 matrix satisfying X²+1 has that polynomial as its characteristic polynomial, whose constant term is +1. This rules out a nonscalar M^n. Thus F_n is zero. If F_d vanishes for an odd d, the Fibonacci matrix formula makes M^d scalar; the determinant gives M^(2d)=−I and hence M^(4d)=I.

If r≥3, M^(bn) squares to −I and has determinant 1. A scalar of determinant 1 squares to +I, so M^(bn) is nonscalar. Its characteristic polynomial is X²+1, hence its trace L_(bn) is zero. If L_(bd) vanishes, the even integer bd gives det M^(bd)=1 and Cayley–Hamilton yields M^(2bd)=−I and M^(4bd)=I. These converse implications exclude every proper divisor d of n in the three cases.

## Integrality and size

Suppose n>1. Form the positive rational
```
B = ∏_{d|n} U_d^(μ(n/d)).
```
Every exact-period prime occurs in the numerator from U_n and in no other term, so P(T) divides B once B is known to be an integer.

Set X=φ^(2b). For odd d, Binet gives U_d=c φ^(−bd)(X^d+ε), where ε=−1 for r=1 and ε=+1 otherwise. The constant c equals 1/√5 for r=2 and equals 1 otherwise. Since Σ_{d|n}μ(n/d)=0 and Σ_{d|n}d μ(n/d)=φ_E(n), one obtains
```
B = φ^(−b φ_E(n)) Φ_n(X)       if ε=−1,
B = φ^(−b φ_E(n)) Φ_n(−X)      if ε=+1.
```
Indeed d and n are odd, and the signs from replacing X by −X cancel. The factor φ is an algebraic unit and the cyclotomic polynomial has integer coefficients. Hence B is both rational and an algebraic integer, so B is an integer.

Put u=φ^(−2). Dividing the Binet expression by φ^(bφ_E(n)) leaves a product of factors (1+εu^(bd)) raised to exponents −1,0,1. Each such factor is at most (1−u^d)^−1 after taking the indicated exponent. Thus the correction is bounded above by ∏_{j≥0}(1−u^(2j+1))^−1. For any finite family with 0≤x_i<1, ∏(1−x_i)≥1−Σx_i. The odd geometric sum is u/(1−u²)=1/√5. Taking the limit proves the displayed constant. Finally bφ_E(n)=φ_E(T)/gcd(2,T/2).

For n=1 the cases T=2,4 have no odd-prime characteristic, as L_1=F_1=1. For r≥3 one directly has P(T)|L_b and L_b=φ^b(1+u^b) with b≥2, which gives the same bound.

## A cutoff consequence

If a set S of exact-period prime factors has already been certified and every unlisted prime characteristic is greater than L≥1, their number N obeys
```
(L+1)^N · ∏_{p∈S}p ≤ P(T) < 2φ^(φ_E(T)/gcd(2,T/2)).
```
In particular the bound remains valid after removing every odd prime divisor of the period index at once. This supplies the groupwise prime quota used for mixed normalized conductors.
