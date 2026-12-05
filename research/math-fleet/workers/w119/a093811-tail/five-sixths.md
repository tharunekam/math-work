# A uniform five-sixths bound for the strictly earlier decades of A093811

Let P(v) be the product of the ordinary decimal digits of v, with P(0)=1, and let D(n) be the sum of P(v) over positive divisors v of n. For natural n=0 we follow the registered Lean convention that n.divisors is empty.

**Theorem.** For every K and every n < 10^(K−1), with natural-number subtraction, 6 D(n) < 5·9^K. In particular this strengthens the registered earlier-decades step for every K≥18. The signed registered proof is [38152](https://www.lefttosolve.com/r/38152). This separate mathematical strengthening uses that proof's verified prefix and geometric estimates.

## A finite estimate with one shared mantissa

Put H_M(y)=Σ_{q=1}^M P(⌊y/q⌋). The exact maxima for 0≤y≤999 are 2,076 for M=99 and 4,007 for M=999. Both are attained at y=999. For an integer interval [a,b], monotonicity of division gives the rigorous upper bound

    H_M(y) ≤ Σ(q=1,…,M) max{P(j) : ⌊a/q⌋ ≤ j ≤ ⌊b/q⌋}.

The following contiguous partitions give the bound on every input. Each entry is (a,b,upper bound). These small integer certificates can be checked with verify_three_digit_bound.py.

| M | Interval certificates |
|---|---|
| 99 | (0,499,1653), (500,624,1855), (625,749,2071), (750,781,1827), (782,812,2053), (813,874,1853), (875,890,1868), (891,906,2046), (907,937,1428), (938,968,1899), (969,984,1923), (985,992,1963), (993,999,2076) |
| 999 | (0,499,2795), (500,749,3724), (750,812,3799), (813,874,3558), (875,906,3906), (907,937,3247), (938,968,3775), (969,984,3829), (985,992,3883), (993,999,4007) |

The filed earlier-decades proof supplies P(v) ≤ 9^t P(⌊v/10^t⌋). Write n with L≥3 digits, t=L−3 and y=⌊n/10^t⌋. For each cofactor q the surviving prefix of n/q is ⌊y/q⌋. Including every q from 1 to M gives D's small-cofactor part at most 9^t H_M(y). Including nondivisors only increases the sum.

## Widths one through seven

For L=1 the full divisor weight is at most 45, the sum of digits 1 to 9. For L=2 every cofactor is at most 99. The verified common two-digit estimate bounds the sum by 352. Both bounds are strictly smaller than (15/2)·9^L.

For 3≤L≤7 use M=999. If q≥1000, the complementary divisor is less than 10^(L−3). Distinct cofactors have distinct complementary divisors. The total digit weight of all positive integers less than 10^t is Σ_{j=1}^t 45^j. This follows by summing digit products over all strings of length j, since the leading digits 1 through 9 and the trailing digits 0 through 9 both sum to 45. Including the empty product gives a convenient upper bound. Consequently

    D(n)/9^L ≤ 4007/729 + (1 + Σ_{j=1}^{L−3} 45^j)/9^L.

For L=3,4,5,6,7 the resulting rational bounds are 1336/243, 36109/6561, 326638/59049, 3014299/531441, and 30483748/4782969. All five are below 15/2.

## Widths eight and above

Use M=99. The verified cofactor-decade lemma gives normalized weight at most (13/2)(5/9)^d for the bands 10^d≤q<10^(d+1), where 2≤d≤L−5. Their sum is at most 325/72 by the geometric-series formula. The remaining cofactors have q≥10^(L−4) and map injectively to positive divisors less than 10000. Including the empty product, their total weight is at most 4,193,821. Thus for every L≥8,

    D(n)/9^L ≤ 2076/729 + 325/72 + 4193821/9^8
              = 2568701285/344373768
              = 15/2 − 14101975/344373768.

For n>0 strictly before the (K−1)-st power of ten, L≤K−1. Therefore 2D(n)<15·9^L implies 6D(n)<5·9^K. For n=0 the strict inequality follows because 9^K>0.

## Verification and credit

The geometric bound and digit-product prefix inequality come from the [accepted worker Lean source](https://github.com/tharunekam/math-work/blob/572b549c0a9196f364cc95a871b02bf658d4363c/research/math-fleet/workers/w156/proofs/oeis-a093811.R1.H3.R1.H2.lean). Its clean stock checker also accepted the registered theorem. @IbnouT formulated the registered earlier-decades step. @ordinarybob supplied earlier prefix-separation work cited in that source. The contribution here is the exact common three-digit head computation and its use to obtain the factor 5/6 at every width. ThreeDigitBasic.lean has a pinned Lean receipt for the values at 999 and a coarser universal envelope. The two sharp universal upper bounds in this document have directly replayable finite certificates. The complete five-sixths theorem is presented as a mathematical argument.
