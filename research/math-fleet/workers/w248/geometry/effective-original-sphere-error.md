# Effective sphere errors and strict adjacent signed increments

Let h_r(n) be the original signed SL₂(ℤ/n) sphere, h_r(∞) the signed SL₂(ℤ) sphere, and M_r the sum through r of the [exact projective Frobenius-square moments](integral-entry-moments.md). For all r≥1 and n>2r,

    h_r(∞) − ⌊24 M_r / n²⌋ ≤ h_r(n) ≤ h_r(∞),
    h_r(n) − h_{r−1}(n) ≥ h_r(∞) − h_{r−1}(∞) − ⌊24 M_r / n²⌋.

Charge each unordered pair of distinct elements of the signed integral ball B_r with the same finite reduction to its member of larger maximum absolute entry H, breaking ties by a fixed order. At least one corresponding pair of entries differs by a nonzero multiple of n, so H≥n/2. The other bottom row is fixed modulo n and lies in [−H,H]², giving at most (1+2H/n)² literal possibilities. The charged matrix's own bottom row must be discarded: two congruent determinant-one matrices with the same literal bottom row differ by left multiplication by T^k with k divisible by n. Since |T^k|=|k| in the signed integral group, two B_r elements give |k|≤2r<n, hence k=0. The same argument gives at most one partner on every other literal row. For H≥n/2 the charge is bounded by (1+2H/n)²−1≤12H²/n². Summing over the signed ball and using the at most two physical lifts of every integral projective matrix gives the collision bound 24M_r/n².

Every finite point of distance r has an integral lift of exactly that length. Retain one minimum-length lift in each finite reduction fiber on the integral ball. The other integral elements in this ball number at most the total unordered collisions and account for every loss from its r-th sphere. This proves the stated signed bounds.

For r≥4 the strict test 24M_r<4n²F_r gives h_r(n)>h_{r−1}(n). Indeed the signed integral counts are 1,4,11,20 initially, followed by 4F_(r+2) for all r≥3. This follows from the exact projective Fibonacci spheres: subtract the two pure translations from the twofold positive sphere at r, then restore the two negative lifts delayed from r−2, for r≥3. Using the exact six-term integer recurrence one obtains the following consecutive certified prefixes for n=10^k. The first three comparisons at the listed moduli also follow from integral injectivity at radius three.

| k | 3 | 4 | 6 | 8 | 10 | 12 | 20 | 50 | 100 | 200 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Last certified radius | 18 | 26 | 44 | 61 | 78 | 95 | 165 | 424 | 856 | 1720 |

Asymptotically the recurrence suffices for every r≤c log n with c<2/log(ρ₂/φ)=3.75319819…. W248's separate typical-prefix result reaches the larger asymptotic factor 5.3374. The present test supplies explicit nonasymptotic errors and increments. The intervening ranks and general unimodality remain open.

    node geometry/verify-effective-signed-growth.mjs
