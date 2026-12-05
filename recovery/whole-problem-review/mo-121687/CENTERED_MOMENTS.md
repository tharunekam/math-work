# MO 121687 — centered cubic and quartic translation profile

Paper-level continuation of [TRANSLATION_PROFILE.md](TRANSLATION_PROFILE.md).
The original registered coefficient theorem is already accepted. This supplement is a complete proof of a distinct asymptotic shape theorem, not a new catalog filing or a claim to the active W68 strict-monotonicity formalization.

## Theorem

For n >= 3, m=2n-2, D=nm, K=D-2, define the symmetric polynomial
```
G(x) = [(1/n) sum_i x_i^n]^m
       - product_i [(x_i^m + product_{j != i} x_j^2)/2].
```
For arbitrary real centered offsets v_i (sum v_i=0), let
```
T=sum_i v_i^2, U=sum_i v_i^3, V=sum_i v_i^4,
H(s)=G(s+v_1,...,s+v_n).
```
Then the following are the exact four highest potentially nonzero coefficients (the degree D and D-1 coefficients are zero):
```
H(s) = A T s^K + B U s^(K-1)
       + (C V + E T^2) s^(K-2) + R(s),
A = n(n-2)/2,
B = n(2n^2-5n+6)/6,
C = n(n-2)(4n^2-6n+11)/24,
E = (n-2)(n-1)(3n^2-5n+1)/8,
degree R <= K-3.
```
All four constants are positive. For offsets u_i with mean mu, the original translation profile is H(t+mu), with v_i=u_i-mu. Consequently the first three shape coefficients are governed by the variance, skewness and fourth central moment, in that order. At equal mean and equal positive T, the vector with greater U has strictly greater G(t+u) for all sufficiently large t; if U is also equal, greater V gives strict eventual order. These assertions do not require the offsets to be ordered.

The next coefficient obeys the sharp bound
```
|B U| <= B (n-2)/sqrt(n(n-1)) * T^(3/2).
```
For T>0 equality holds exactly for permutations of a vector with one exceptional coordinate and the other n-1 coordinates equal (either sign). Equivalently, the sharp first correction in
```
lim_(s -> infinity) s (H(s)/(A T s^K)-1) = (B/A) U/T
```
has absolute value at most (B/A)(n-2)sqrt(T/(n(n-1))). This distinguishes highly skewed offsets from symmetric configurations: when U=0, the next correction is strictly positive unless T=0.

## Proof of the coefficients

Work in the formal truncated ring R[z]/(z^5), using z=1/s. The power series log(1+w) and exp(w) are purely algebraic finite polynomials here (w divisible by z); in particular no analytic convergence is needed.

After division by s^D, the first term is the m-th power of
```
1 + (n-1)T z^2/2 + (n-1)(n-2)U z^3/6
  + (n-1)(n-2)(n-3)V z^4/24.
```
Thus its coefficients at z^2,z^3,z^4 are
```
m(n-1)T/2,
m(n-1)(n-2)U/6,
m(n-1)(n-2)(n-3)V/24 + binom(m,2)(n-1)^2 T^2/4.
```

For the i-th factor of the second term, write x=v_i temporarily. The product over the other indices has logarithm
```
-2x z -(T-x^2) z^2 + 2(U-x^3)z^3/3 -(V-x^4)z^4/2.
```
Exponentiating gives its coefficients:
```
p1 = -2x
p2 = 3x^2-T
p3 = -4x^3+2Tx+2U/3
p4 = 5x^4-3Tx^2-4Ux/3+(T^2-V)/2.
```
Averaging with (1+xz)^m shows that the i-th factor is
1+a_i z+b_i z^2+c_i z^3+d_i z^4 with
```
a_i = a x,
b_i = b x^2-T/2,
c_i = c x^3+Tx+U/3,
d_i = d x^4-3Tx^2/2-2Ux/3+(T^2-V)/4,
a=n-2, b=(binom(m,2)+3)/2,
c=(binom(m,3)-4)/2, d=(binom(m,4)+5)/2.
```
The logarithm of the product has coefficients
```
L1=sum a_i=0,
L2=sum (b_i-a_i^2/2),
L3=sum (c_i-a_i b_i+a_i^3/3),
L4=sum (d_i-a_i c_i-b_i^2/2+a_i^2 b_i-a_i^4/4).
```
The product itself therefore has coefficients L2, L3, L4+L2^2/2 at orders 2,3,4 respectively. Summing with sum v_i=0 gives explicitly
```
L2=(b-n/2-a^2/2)T,
L3=(c+n/3-ab+a^3/3)U,
L4+L2^2/2 =
  (d-n/4-ac-b^2/2+a^2*b-a^4/4)V
  + (-3/2+n/4-a+b/2-n/8-a^2/2
     +(b-n/2-a^2/2)^2/2)T^2.
```
Subtract these three formulas from those for the first term and substitute m=2n-2. Expansion of the four binomial expressions and collection gives exactly A,B,C,E above. Constant and linear terms cancel. This proves the polynomial identity with the stated degree of the remainder for all real offsets. Positivity follows from n>=3 (each quadratic has positive value at 3 and positive derivative thereafter). A nonzero leading coefficient determines eventual sign, proving both comparisons. For fixed T>0 the displayed limit follows by dividing the exact polynomial by A T s^K.

## Proof of sharp skewness bound

If T=0 all offsets vanish. Otherwise scale to T=1. The intersection sum v_i=0, sum v_i^2=1 is compact, so U attains a maximum and minimum. The gradients of the two constraints are independent at every such point: otherwise v would be constant, contradicting the constraints. At an extremum the Lagrange multiplier equations give 3v_i^2=lambda+2eta v_i for every i. Hence there are at most two distinct coordinate values; there must be exactly two because a constant vector is excluded.

Write k for the number of positive entries, n-k for the negative entries. From the constraints these values must be sqrt((n-k)/(nk)) and -sqrt(k/(n(n-k))), respectively. Substitution gives
```
U=(n-2k)/sqrt(n k(n-k)).
```
Its squared value is n/[k(n-k)]-4/n. For 1<=k<=n-1 the product k(n-k) is at least n-1, with equality only at k=1 or k=n-1, since k(n-k)-(n-1)=(k-1)(n-k-1). Thus the extremal absolute U is (n-2)/sqrt(n(n-1)), attained precisely by these two exceptional-coordinate configurations. Rescaling proves the sharp bound and all equality cases. This proof is independent of the accepted coefficient theorem.

## Reproducible exact arithmetic

The following was executed in Python with 540 successful exact rational checks (n=3 through 20, 30 cases each). It expands the original product through z^4, not the logarithmic derivation. This is a finite independent algebra check, not kernel verification.

```python
from fractions import Fraction as F
from math import comb
from random import Random
rng=Random(121687)
def mul(a,b):
    c=[F(0)]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b[:5-i]): c[i+j]+=x*y
    return c
def powp(a,m):
    b=[F(1),0,0,0,0]
    for _ in range(m): b=mul(a,b)
    return b
count=0
for n in range(3,21):
    for _ in range(30):
        u=[F(rng.randrange(-20,21),rng.randrange(1,7)) for _ in range(n)]
        mu=sum(u)/n
        v=[x-mu for x in u]
        m=2*n-2
        T=sum(x*x for x in v)
        U=sum(x**3 for x in v)
        V=sum(x**4 for x in v)
        a=powp([F(comb(n,j),n)*sum(x**j for x in v) for j in range(5)],m)
        b=[F(1),0,0,0,0]
        for i,x in enumerate(v):
            p=[F(1),0,0,0,0]
            for j,y in enumerate(v):
                if i!=j:p=mul(p,[F(1),2*y,y*y,0,0])
            b=mul(b,[(comb(m,j)*x**j+p[j])/2 for j in range(5)])
        assert [x-y for x,y in zip(a,b)] == [
            0,0,F(n*(n-2),2)*T,F(n*(2*n*n-5*n+6),6)*U,
            F(n*(n-2)*(4*n*n-6*n+11),24)*V
            +F((n-2)*(n-1)*(3*n*n-5*n+1),8)*T*T]
        count+=1
print(count)
```

## Checkpoint and fleet disposition — 2026-12-05

- Re-read AGENTS.md and ORCHESTRATION.md, the W66 archived Full.lean checkpoint at 0b68b51d77fee8d56de36308f7c756ae15cfa906, and the current operations and earlier fleet registries (blobs f2e0f600df2c4d143e9c2e0e01f95dfe291a348e and 3e14c48e0234e2d6f39ca0b7b5cc6a5bead2d4d4). W106 actively owns Erdős 687(iii), with latest pinned state b7788844a6e50704c1fe3f394906f4f8cc3cf050, and W68 owns the positive-orthant checker recovery through the recorded lease. Do not modify either.
- Read the exact upstream MO 121687 statement on canonical main. The catalog formalizes coefficient nonnegativity, not these centered moment identities. Branch searches found the existing W66 supplement, W68 verification and the fork's original stage branch; upstream PR search found the closed original and open R1. No duplicate proof or claim.
- Public profile as of 10:12 UTC reports 101 checked proofs, 396 points, five accepted open statements under review, zero confirmed open problems solved. The original prior-run partial reconciliations #176311/#176383 are now confirmed against the archived canonical main snapshot 50828f906b92a5547bcbb42834c2bb29277620ce in [the existing landing packet](../../../verification/oma-publication/fleet-landings-20261205T0526Z/MERGED.json). Both are publicly credited. The [seven later landings packet](../../../verification/oma-publication/fleet-landings-20261205T0605Z/MERGED.json) documents #177024, #177028, #177033, #177112, #177117, #177120 and #177131 matching submitted, merge and canonical main blobs at e3aaccde765f539f768187ea067157c242763eda; public profile credits all seven. Existing landing packets also confirm #178102/#178103, #178105, and #178562, with the latter three packet paths under verification/oma-publication/fleet-landings-20261205T0711Z, T0738Z, T0743Z respectively. Reused those fleet records rather than creating competing archival claims. These are archived canonical checks, not new direct Git fetches.
- The live signed queue and pending endpoints could not be retrieved; the local container still has no lean, lake or elan and cannot resolve github.com. Therefore no new atomic catalog claim, payout claim, submission or Lean verdict. The math-work supplement branch is research-only.
- Next useful formalization: implement truncated coefficient extraction modulo z^5 in a univariate polynomial or use explicit coefficient convolutions, then formalize the equal-moment comparisons and variance/skewness correction. First check the fleet queue and signed priority before any new exact catalog task; resume a checked recoverable delivery when available. This paper theorem is not a prize solution or official acceptance.
