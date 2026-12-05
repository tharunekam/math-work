# MO 121687 — sharp fourth-moment envelope of the translation profile

Continuation of [CENTERED_MOMENTS.md](CENTERED_MOMENTS.md). This is a standalone mathematical supplement, not a registered catalog target, new filing, or claim of prize eligibility. The fourth-moment inequalities themselves are classical-type inequalities; the contribution here is a self-contained proof with complete equality cases and application to the exact translation coefficient.

## Statement

Let n >= 3 and v be a real n-vector with sum v_i = 0 and T = sum v_i^2 > 0. Write U = sum v_i^3, V = sum v_i^4. Set

    L_n = n / (floor(n/2) ceil(n/2)) - 3/n,
    M_n = n/(n-1) - 3/n.

Then

    L_n T^2 <= V <= M_n T^2.

For n=3 both bounds equal T^2/2 for every centered vector. For n>=4, equality at the lower bound holds precisely for two-level vectors whose multiplicities differ by at most one; equality at the upper bound holds precisely for two-level vectors with multiplicities 1 and n-1. Here a two-level vector consists of k copies of a positive value and n-k copies of a negative value, determined by the centering and T constraints.

In addition,

    V >= T^2/n + U^2/T,

with equality exactly for two-level vectors, and when U=0,

    V <= T^2/2,

with equality exactly for vectors having two nonzero entries of opposite sign and equal magnitude. The last equality description is for T>0, including n=3: if U=0 and n=3, the identity U=3v_1 v_2 v_3 implies one zero entry.

For the polynomial H(s) of CENTERED_MOMENTS.md with K=2n(n-1)-2, its coefficient Q of s^(K-2) is C V + E T^2, where

    C=n(n-2)(4n^2-6n+11)/24 > 0,
    E=(n-2)(n-1)(3n^2-5n+1)/8 > 0.

Consequently its exact sharp range at fixed T is [(E+C L_n)T^2,(E+C M_n)T^2], with the preceding equality cases. When U=0 its sharp upper endpoint is instead (E+C/2)T^2; this is strictly smaller for n>=4. The simultaneous skewness/quartic constraint is Q >= (E+C/n)T^2 + C U^2/T, with equality exactly at two-level vectors. These results describe the correction in the large common-translation expansion, not positivity of an additional registered target.

## Proof: global sharp extrema

Normalize T=1 by homogeneity. For n=3, writing the entries a,b,c, the identity a+b+c=0 gives ab+bc+ca=-1/2. Squaring and using abc(a+b+c)=0 yields a^2 b^2+b^2 c^2+c^2 a^2=1/4. Squaring T gives V=1/2.

Now suppose n>=4. The centered unit sphere is compact, and the gradients of its two constraints are independent (otherwise the coordinates are all equal). At any extremum of V, real multipliers lambda, mu satisfy

    4v_i^3 - 2lambda v_i - mu = 0.

Therefore there are at most three distinct coordinate values. One is impossible since T=1. The second-order necessary condition is that the quadratic form

    Q_tan(h)=sum_i (12v_i^2 - 2lambda) h_i^2

is nonnegative at a minimum and nonpositive at a maximum on the tangent space sum h_i=sum v_i h_i=0. This follows, for example, by taking the second derivative of V along the centered sphere curve v cos(t||h||)+(h/||h||) sin(t||h||) (for h!=0), and substituting the multiplier equation. Thus no sufficiency of stationarity is being assumed.

Suppose three distinct values a<b<c occur with positive multiplicities r,s,t. Since these are all the roots of the multiplier cubic, their sum is zero. Put A=b-a>0 and B=c-b>0. Differentiating the factored cubic 4(X-a)(X-b)(X-c), the diagonal quadratic-form coefficients at these three roots are respectively

    4 A(A+B), -4AB, 4 B(A+B).

At a maximum, neither extreme value can occur twice: taking h=1,-1 on two identical extreme coordinates and zero elsewhere would be tangent and give Q_tan(h)>0. Hence r=t=1 and s=n-2. Centering and a+b+c=0 yield (n-3)b=0, so b=0, a=-c. Such a point has V=1/2. It cannot be a global maximum: the centered two-level vector with multiplicities 1,n-1 has V=M_n, and

    M_n-1/2 = (n-2)(n-3)/(2n(n-1)) > 0.

At a minimum, the middle value cannot occur twice by the same tangent-direction argument, now giving Q_tan(h)<0. Hence s=1. Define h to be constant within each of the three groups, with group sums -B, A+B, -A respectively. Its coordinate sum and dot product with v vanish, since -aB+b(A+B)-cA=0. The exact second variation is

    Q_tan(h)/4
      = A(A+B) B^2/r - AB(A+B)^2 + B(A+B) A^2/t
      = AB(A+B) [ B/r + A/t - (A+B) ] < 0.

The strict inequality follows from r+t=n-1>=3, so at least one of r,t exceeds one. This contradicts the minimum condition. All global extrema therefore have exactly two levels.

With k positive entries and n-k negative entries, solving the centering and norm constraints gives values sqrt((n-k)/(nk)) and -sqrt(k/(n(n-k))). Direct substitution yields

    V = ((n-k)^3+k^3)/(n^2 k(n-k))
      = n/[k(n-k)] - 3/n.

The product k(n-k) has its minimum n-1 only at k=1,n-1 and its maximum floor(n/2)ceil(n/2) only at the balanced multiplicities. Both extrema are attained by the displayed vectors. Rescaling establishes the claimed bounds and exact equality classifications.

## Proof: joint moment constraints

The identity

    sum_i (v_i^2 - (U/T)v_i - T/n)^2
        = V - U^2/T - T^2/n

gives the first joint bound. The residual sum of squares vanishes exactly if all entries solve the same quadratic X^2-(U/T)X-T/n=0. The two roots are distinct and have opposite signs. Conversely, if all entries take two values a,b, the polynomial relation v_i^2=(a+b)v_i-ab, summed first alone and then against v_i, shows -ab=T/n and a+b=U/T. This proves the exact equality condition.

For the zero-skewness upper bound let M=max_i |v_i|>0. Negate all entries if needed so a coordinate equals M. Since U=0, the sum of cubes of absolute values of negative entries is the sum of cubes of positive entries, hence at least M^3. For any finite list w_j>=0, sum w_j^3 <= (sum w_j^2)^(3/2): every w_j <= sqrt(sum w_j^2), and multiply by w_j^2 and sum. The negative entries therefore contribute at least M^2 to T; the distinguished positive entry contributes M^2, yielding T>=2M^2. Finally

    V=sum_i v_i^4 <= M^2 T <= T^2/2.

If equality holds then T=2M^2 and every nonzero entry has magnitude M (from equality in the first inequality). There are exactly two nonzero entries, and centering forces opposite signs. Conversely such a vector has U=0 and V=T^2/2.

Multiplying these sharp inequalities by the positive constant C and adding E T^2 proves every claim about Q. All extremal vectors are allowable real centered offsets, and can be sorted and translated to nonnegative ordered offsets without changing their centered moments.

## Reproducible finite control

Executed Python exact-integer/rational checks: 1989 global-bound/formula tests and 540 zero-skewness tests (2529 total). This tests the algebra and equality cases, not a substitute for the universal proof.

```python
from fractions import Fraction as F
from random import Random
rng=Random(121687)
c=z=0
for n in range(3,21):
    lo=F(n,(n//2)*((n+1)//2))-F(3,n)
    hi=F(n,n-1)-F(3,n)
    for k in range(1,n):
        v=[n-k]*k+[-k]*(n-k)
        t=sum(x*x for x in v); q=sum(x**4 for x in v)
        assert F(q,t*t)==F(n,k*(n-k))-F(3,n)
        assert lo<=F(q,t*t)<=hi
        if n>3:
            assert (F(q,t*t)==hi)==(k in (1,n-1))
            assert (F(q,t*t)==lo)==(k in (n//2,(n+1)//2))
        c+=1
    for _ in range(100):
        a=[rng.randrange(-30,31) for _ in range(n)]
        v=[n*x-sum(a) for x in a]
        t=sum(x*x for x in v); q=sum(x**4 for x in v)
        if t: assert lo<=F(q,t*t)<=hi
        c+=1
    for _ in range(30):
        a=[rng.randrange(0,31) for _ in range(n//2)]
        v=a+[-x for x in a]+[0]*(n%2)
        t=sum(x*x for x in v); q=sum(x**4 for x in v)
        assert 2*q<=t*t
        assert (2*q==t*t)==(sum(x!=0 for x in a)<=1)
        z+=1
print(c,z,c+z)
```

## Fleet checkpoint — December 5, 2026

- Read FLEET_SETUP.md, ORCHESTRATION.md, W66's saved strict-monotonicity Full.lean at 0b68b51d77fee8d56de36308f7c756ae15cfa906, and this branch's preceding centered-moment checkpoint. The expected legacy W66 STATE.json path is absent on both the worker branch and archive; the immutable Full.lean and supplement supply the actual recoverable checkpoint.
- Read both registries: legacy control blob 3e14c48e0234e2d6f39ca0b7b5cc6a5bead2d4d4 and operations blob 7d598188b31f9394bd957cd7af4b14072d08f0db (revision 2164). Original mo-121687 is complete. W68's typed recovery is now COMPLETE, with receipt pinned at 9a0c7092bddaed0166c99c3dcf9420c4d8388ce2. Main's verification/mo-121687/strict-positive-orthant-20261205/README.md and receipt.json independently report all eight supplement/review modules passed Lean 4.33.1, formal revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, run 47505303561. Final theorem uses only propext, Classical.choice, Quot.sound; no sorryAx in its axiom report. This is W66's previous strict positive-orthant theorem repaired and replayed by W68, NOT the present quartic theorem. W106 remains owner of Erdős 687(iii), pinned e62e5f7403f0733a2ec6eecdb12facca08281230. Do not alter that research or W68's other assignments. The older W66 recovery task still has an expired work lease despite W68's separate completed recovery; leave registry mutation to the owner rather than claiming an unrelated new target.
- Branch searches for mo121687/mo-121687 in math-work and the submission fork show the prior supplement, W68 archive and verification branches, and the original stage branch. Upstream PR search returned the closed original #18473 and open #110491 (R1). The quartic theorem is outside those exact catalog paths. No claim or upstream PR opened.
- Older fleet landings: read canonical-main and public-credit evidence in main's verification/oma-publication/reconciliation/2026-12-05/canonical-pr-landings-180724-181060.json (blob fc09923bcf8d3fd57e4e105376b36a8f1fc1cccc), canonical-pr-landing-181096.json (a81e3ba2b0dea641f46b08ee9f64fdc7a4519620), and credited-steps-180724-181060-181096.json (7f6a3b78065ca17efd0dd4a1afd6877e20abe9d5). They match exact head/merge blobs and archived public ledger responses for #180724 (Erdős 1160), #181060 (Alspach), #181096 (Erdős 142). #181060 and #181096 now also appear merged in GitHub author PR search. This is fleet-wide reduction-step credit, not a new root solution. Newer #181544 (Erdős 1052 reduction) appears merged at 11:37:01 UTC in author PR search; exact canonical-main read returned HTTP 429, and the public ledger endpoint was inaccessible, so its byte/credit reconciliation is incomplete. No repeat filing. The public contributor page returned an older 05:28 UTC snapshot (84 proofs, 320 points), predating the prior checkpoint's 10:12 UTC snapshot; do not replace the newer archived totals with this stale result.
- Live pending/earliest and signed submissions endpoint could not be retrieved. Local shell still has no Lean, Lake or Elan, and git ls-remote failed DNS resolution. No atomic claim or official checker run for the new theorem; no upstream filing, cash prize, or new public credit asserted. Recheck live priority and exact target before any new claim. No work on the already open R1.
- Next formalization: the sum-of-squares identity and zero-skewness bound admit elementary finite-sum Lean proofs without Lagrange multipliers. The full quartic extrema proof needs a centered-sphere tangent variation or a replacement algebraic inequality; do not report a kernel result until pinned replay. Resume an eligible checked delivery or exact prize target once live priority and toolchain are available.
