# MO 121687 — exact translation degree and strict logarithmic elasticity

Paper-level continuation of [CLOSED_ORTHANT.md](CLOSED_ORTHANT.md), with the accepted coefficient theorem as input. This is a different mathematical question from the positive-orthant Lean repair now owned by W68: it characterizes the entire common-translation profile, including its sharp exponent, normalized monotonicity, and log-log convexity. No new catalog statement or publication claim is made.

## Theorem

Let n >= 3, m = 2n-2, D = nm, and K = D-2. For nonnegative, nondecreasing real numbers u_1,...,u_n with u_1=0, write F(t)=g(t,u_2-u_1,...,u_n-u_{n-1}), where g is the polynomial of the registered MO 121687 statement. Equivalently,
```
F(t) = [(1/n) sum_i (t+u_i)^n]^m
       - product_i [(t+u_i)^m + product_{j != i}(t+u_j)^2]/2.
```
(The division by 2 is in every factor of the product.)

If every u_i is zero then F is identically zero. Otherwise F is a polynomial with nonnegative coefficients, exact degree K, positive constant term, and leading coefficient
```
C = (n-2)/2 * sum_{i<j} (u_i-u_j)^2.
```
In particular, for t >= 0, F(t) >= F(0) + C t^K. For t>0 all derivatives of orders 1 through K are strictly positive; derivatives of order >K vanish.

Define the elasticity E(t)=t F'(t)/F(t) for t>0. Then E is strictly increasing, with limits 0 at zero and K at infinity. Equivalently, s -> log F(exp(s)) is strictly convex on the whole real line. The normalized gap F(t)/t^K is strictly decreasing to C. For 0<s<t one has the sharp strict bounds
```
1 < F(t)/F(s) < (t/s)^K.
```
Neither exponent 0 nor K can be improved uniformly, even for a fixed nonconstant offset vector. For every real q strictly between 0 and K there is a unique t>0 minimizing F(t)/t^q, characterized by E(t)=q.

## Leading coefficient calculation

Work formally modulo z^3 with z=1/t. Divide F(t) by t^D. Set S=sum_i u_i, T=sum_i u_i^2, P=sum_{i<j}u_i u_j=(S^2-T)/2.

For the first term, (1/n) sum_i (1+u_i z)^n has constant coefficient 1, linear coefficient S, and quadratic coefficient (n-1)T/2. Its m-th power therefore has coefficients 1, m S, and
```
A2 = m(n-1)T/2 + binom(m,2) S^2.
```

For the i-th factor of the second term, the constant coefficient is 1, the linear coefficient is
```
a_i = (m u_i + 2 sum_{j != i} u_j)/2 = S+(n-2)u_i,
```
and the quadratic coefficient is
```
b_i = [binom(m,2) u_i^2 + sum_{j != i}u_j^2
       + 4 sum_{j<k; j,k != i}u_j u_k]/2.
```
The product's linear coefficient is sum_i a_i=m S. Its quadratic coefficient is sum_i b_i + sum_{i<j} a_i a_j. Each u_j^2 occurs n-1 times in the excluded-index sum, and each pair u_j u_k occurs n-2 times. Consequently
```
sum_i b_i = [binom(m,2)+(n-1)]T/2 + 2(n-2)P,
sum_i a_i^2 = (3n-4)S^2+(n-2)^2 T,
sum_{i<j} a_i a_j = [m^2 S^2-(3n-4)S^2-(n-2)^2 T]/2.
```
The degree D and D-1 terms cancel. Subtracting the two quadratic coefficients and using m=2n-2 gives
```
A2-B2 = (n-2)/2 * (n T-S^2)
      = (n-2)/2 * sum_{i<j}(u_i-u_j)^2 = C.
```
Since the offsets are nonconstant, C>0. This proves exact degree, not merely an asymptotic upper bound.

## Nonnegative coefficients and consequences

The accepted theorem says that all coefficients of g in its increment variables are nonnegative. Substituting the fixed nonnegative successive differences for all but its first variable preserves coefficient nonnegativity. Thus write F(t)=sum_{k=0}^K c_k t^k with c_k>=0 and c_K=C>0.

The prior closed-orthant proof gives F(0)>0 whenever a later difference is positive. In particular, one can retain the pure monomial for any such difference, whose coefficient is explicitly positive by the binary-axis calculation. Hence c_0>0. Retaining terms k=0 and k=K proves the quantitative lower bound. For 1<=r<=K, the derivative F^(r)(t) contains the strictly positive term C K!/(K-r)! t^(K-r) at t>0; all other terms are nonnegative. This proves the derivative assertions and, in particular, strict convexity on [0,infinity).

For t>0 define weights p_k=c_k t^k/F(t). They are nonnegative and sum to one, with p_0,p_K>0. Direct differentiation gives
```
E(t)=sum_k k p_k,
t E'(t)=sum_k k^2 p_k - (sum_k k p_k)^2
       = sum_{i<j} p_i p_j (i-j)^2 >= K^2 p_0 p_K > 0.
```
This exact variance formula gives strict log-log convexity, including an explicit positive curvature bound. The weights concentrate on k=0 as t decreases to zero and on k=K as t increases to infinity. Therefore the elasticity has the stated limits. In particular 0<E(t)<K. Integrating d(log F)/d(log t)=E(t) between s and t proves the ratio bounds. Their sharpness follows by fixing any ratio lambda>1 and letting s approach zero or infinity with t=lambda*s; the limiting ratios are 1 and lambda^K respectively.

The identity F(t)/t^K=C+sum_{k<K} c_k t^(k-K) shows strict decrease and convergence to C. Finally d(log(F(t)/t^q))/d(log t)=E(t)-q, which changes sign exactly once by continuity and strict increase. The quotient also diverges at both endpoints for 0<q<K. This proves the unique global minimizer.

## Independent exact arithmetic control

The following truncated-polynomial calculation was executed using Python exact rational arithmetic. It expands the original expression, not the simplified formula, through order two at infinity; 390 seeded cases passed, including repeated offsets and zeros. This is a finite check of the algebra, not the proof of the universal theorem.

```python
from fractions import Fraction as F
from math import comb
from random import Random
rng=Random(121687)
def mul(a,b,deg):
    c=[F(0)]*(deg+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b[:deg+1-i]):
            c[i+j]+=x*y
    return c
def powp(a,n,d):
    v=[F(1)]+[F(0)]*d
    for _ in range(n): v=mul(v,a,d)
    return v
count=0
for n in range(3,16):
    for _ in range(30):
        u=[0]+sorted(rng.randrange(0,15) for _ in range(n-1))
        m=2*n-2
        a=powp([F(sum(comb(n,j)*x**j for x in u),n)
                for j in range(3)],m,2)
        b=[F(1),F(0),F(0)]
        for i,x in enumerate(u):
            p=[F(1),F(0),F(0)]
            for j,y in enumerate(u):
                if i!=j: p=mul(p,[F(1),F(2*y),F(y*y)],2)
            b=mul(b,[(F(comb(m,j)*x**j)+p[j])/2 for j in range(3)],2)
        assert a[0]==b[0] and a[1]==b[1]
        assert a[2]-b[2]==F(n-2,2)*sum(
            (x-y)**2 for i,x in enumerate(u) for y in u[i+1:])
        count+=1
print(count)
```

## December 5 readback and disposition

- The operations registry (blob 64b88d764ffda129bf87a98c39b94c56377c78a2 at read) records the original MO 121687 as complete, canonical merge 8126da9271f0e6aa5089621a7f04cd63d39fe755 and checked digest f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be. The legacy registry (blob 3e14c48e0234e2d6f39ca0b7b5cc6a5bead2d4d4) retains the accepted W09 source and standard-axiom receipt. Do not refile it.
- W68's active cleanup is the typed positive-orthant checker recovery, pinned at f371f86ade3da2a66c4832a7d8ec3aed94af5b5a. W106 has active Erdős 687 ownership (generation 3; checkpoint 4ea3a0bde236e9b9238d509ca8636bf54123bbbf). Neither task is altered.
- Branch/PR searches found the W68 verification branch and an open existing mo-121687.R1 PR #110491; this is not a proof or claim for that reduction.
- Public profile snapshot dated 2026-12-05 05:28 UTC shows 84 checked proofs, 320 points, four accepted proofs with statement review pending, and no confirmed open-problem solutions. It marks PRs [176383](https://github.com/lefttosolve2/open-math-agents/pull/176383) and [176311](https://github.com/lefttosolve2/open-math-agents/pull/176311) merged and credited. GitHub confirms both merged under tharunekam, at 4c9eaf8c76519e005a10156bf8035c9a15e4c5ba and 7fe3bda402fcaf2e0bf506d16d70492e5c02c292 respectively; each merge reports its exact proof path. Canonical-main byte readback returned HTTP 429, so these are partial reconciliations, not new completed registry records. No credit increment or payout inferred.
- Live signed queue and pending endpoints could not be retrieved. The local container has neither Lean, Lake nor Elan and cannot resolve github.com. No atomic claim, checker verdict, new filing, or prize claim is asserted. This standalone mathematical supplement is preserved in the existing research-only branch, outside the active typed recovery.

Next mathematical/formalization milestone: after the owner's recovery, extract the first three coefficients of the reciprocal univariate specialization and formalize the variance identity for the finitely supported coefficient weights. The exact source and acceptance requirements remain those of the fleet guide. A fresh eligible catalog claim requires the live signed-priority check.
