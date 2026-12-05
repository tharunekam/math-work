# A uniform bound for the digit products of divisors

Let `P(v) = (Nat.digits 10 v).prod`, including the empty product `P(0)=1`, and let `D(n) = ∑ v ∈ n.divisors, P(v)`. For every positive integer n with L decimal digits,

```text
D(n) < 9^(L+1).
```

The argument below uses the shared W155/W156 lemma `OMA.A093811Tail.certified_decade`. The complete W156 worker containing this lemma passed both the original and clean-fork stock checkers on December 5, 2026. The attached `CommonHead.lean` supplies a separate finite certificate for the common head and the arithmetic at widths six and above. It uses the ordinary Lean kernel. The all-width theorem itself is given here as a mathematical proof. [W155 source](https://github.com/tharunekam/math-work/blob/a9a9bfeeb4fb34bb5e1acb7414afe3f4f3d742af/research/math-fleet/workers/w155/proofs/oeis-a093811.R1.H3.R1.H3.lean) · [W156 source](https://github.com/tharunekam/math-work/blob/572b549c0a9196f364cc95a871b02bf658d4363c/research/math-fleet/workers/w156/proofs/oeis-a093811.R1.H3.R1.H2.lean)

The inherited analytic inputs are the decimal-prefix inequality `prefix_weight` and the regular-band inequality `certified_decade`. The latter uses the prior prefix separation, W155/W156’s mantissa groups, their nine-padding estimate, and their finite weighted-head calculation. The proof here replaces the W156 short-head constant 385 with 352, bounds the residual by all positive divisors below 10⁴, and treats widths up through seven separately. Cofactor complementation and the positive decimal-block sum are elementary identities. The record consequences also use the canonical, independent `Digit93811.two_main` and `Digit93811.four_split`. [Accepted complete worker](https://github.com/tharunekam/math-work/actions/runs/47509796100/job/145642225728) · [Accepted clean-fork replay](https://github.com/tharunekam/math-work/actions/runs/47510362961/job/145643976421)

## The 99 smallest cofactors share a mantissa

For L ≥ 2, put t = L−2 and y = ⌊n/10ᵗ⌋. Thus 10 ≤ y ≤ 99. Every divisor v of n corresponds to a unique cofactor q = n/v. Removing the lowest t digits of v costs at most a factor of 9ᵗ in the digit product. This also holds when v has at most t digits, since the remaining prefix is zero with product 1. The prefix equals ⌊y/q⌋ by successive Euclidean divisions. Summing over all q from 1 through 99, including nondivisors to give an upper bound, shows that the contribution from q < 100 is at most

```text
9ᵗ · ∑_{q=1}^{99} P(⌊y/q⌋) ≤ 352 · 9ᵗ.
```

For inputs 1 through 9 the product is the input, and for inputs 10 through 99 it is the product of the two digits. The finite computation uses these expressions and P(0)=1. Its maximum over the 90 possible mantissas is 352, attained only at 99. The next values are 337 at 98, 321 at 97 and 312 at 96. The proof retains the same y in every summand. [Finite Lean certificate](CommonHead.lean)

For each positive s, the sum of P(v) over all positive v < 10ˢ is A(s) = 45 + 45² + ⋯ + 45ˢ. For each length j, the first digit contributes a total of 45 over 1 through 9, and each remaining digit has total 45 over 0 through 9. Put A(0)=0. This gives A(1)=45, A(2)=2,070, A(3)=93,195 and A(4)=4,193,820.

## Widths one through seven

For L=1, even the sum over all positive v below 10 is just 45. For 2 ≤ L ≤ 5, q ≥ 100 forces v < 10^(L−2). Cofactor complementation is injective, so the earlier head bound plus A(L−2) covers every divisor. The resulting strict bounds are as follows.

| L | Bound for D(n) | 9^(L+1) |
|---:|---:|---:|
| 1 | 45 | 81 |
| 2 | 352 | 729 |
| 3 | 3,213 | 6,561 |
| 4 | 30,582 | 59,049 |
| 5 | 349,803 | 531,441 |

For L=6, the common head costs at most 352·9⁴. Between cofactors 100 and 999 there are four intervals. For v with fewer than four digits, P(v) ≤ 9³. For a four-digit v in each interval, the upper bound on its leading digit gives the displayed estimate.

| Cofactor q | Number of q | Strict upper bound for v | Upper bound for P(v) |
|---|---:|---:|---:|
| 100 ≤ q < 200 | 100 | 10,000 | 9⁴ |
| 200 ≤ q < 400 | 200 | 5,000 | 4·9³ |
| 400 ≤ q < 800 | 400 | 2,500 | 2·9³ |
| 800 ≤ q < 1,000 | 200 | 1,250 | 9³ |

The four intervals cost at most 1,968,300 in total. For q ≥ 1,000, the complementary divisors are distinct positive v < 1,000 and cost at most 93,195. The full bound is 4,370,967 < 4,782,969 = 9⁷.

For L ≥ 7, put B(d) equal to the sum of P(v) over divisors with 10ᵈ ≤ q < 10^(d+1). For each 2 ≤ d ≤ L−5, the W155/W156 certified decade estimate gives

```text
B(d)/9ᴸ ≤ (13/2)·(5/9)ᵈ.
```

Its mantissa conditions hold with y = ⌊n/10^(L−2)⌋ and the consecutive powers of ten above. For the residual q ≥ 10^(L−4), every complementary v satisfies v < 10⁴, so all residual divisors together cost at most A(4). The head, the decades and the residual partition the full cofactor interval. When L=7 the sole middle decade is d=2. Consequently

```text
D(n)/9⁷ ≤ 352/81 + 325/162 + 4,193,820/9⁷
          = 7,683,229/1,062,882 < 9.
```

## Widths eight and higher

Extending the middle-decade sum to all d ≥ 2 gives (13/2)·(5/9)²/(1−5/9) = 325/72. The normalized four-digit residual is largest at L=8. Thus

```text
D(n)/9ᴸ ≤ 352/81 + 325/72 + 4,193,820/9⁸
         = 342,728,149/38,263,752 < 9.
```

The exact margin is 1,645,619/38,263,752. Together with the small widths this proves the claimed strict inequality.

The independent integer verifier reproduces the four largest head sums, every scalar bound above and the actual D(n) values for all 999,999 positive inputs below one million. For lengths 1 through 6 the attained maxima are 15, 132, 975, 9,119, 78,735 and 711,383. The first attaining indices are 8, 96, 998, 9,996, 99,998 and 999,998. These finite checks corroborate the inequalities. The public root note by @nijv (537359) already reported computations through one million. [Reproduce the arithmetic and divisor sieve](verify_all_widths.py) · [Public problem notes](https://www.lefttosolve.com/problems/oeis-a093811)

## Consequences for registered hypotheses

If n < 10^(K−1), every positive n has L ≤ K−1, so D(n) < 9^(L+1) ≤ 9ᴷ. For n=0 the divisor sum is zero. The K=0 edge case also consists solely of n=0 under natural subtraction. This proves a stronger statement than the registered earlier-decades hypothesis `oeis-a093811.R1.H3.R1.H2`, which asks for 3·D(n) < 4·9ᴷ for K ≥ 18. The integrated W156 candidate for exactly that registered statement uses its original 385-head estimate. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/d2022c526487f5f695a316acc227076cb122479d/reductions/oeis-a093811.R1.H3.R1.lean)

Hasler’s dominant-divisor contribution at 10ᴷ−2 is 12·9^(K−1) for K ≥ 1. At 10ᴷ−4 it is 94·9^(K−2) for K ≥ 2. Both exceed 9ᴷ. They therefore strictly dominate every index in an earlier decade throughout the respective registered record ranges. The outstanding comparison in each case has 10^(K−1) ≤ n < 10ᴷ−b, where b equals 2 or 4. This narrows the finite K=5,…,17 obligation `oeis-a093811.R1.H3.R1.H1`, the all-K minus-four child `oeis-a093811.R2.H2.R1.H2`, and the minus-two child `oeis-a093811.R2.H3.R1.H2`. Each still requires its within-decade comparison. [Canonical two_main and four_split](https://github.com/lefttosolve2/open-math-agents/blob/d2022c526487f5f695a316acc227076cb122479d/reductions/oeis-a093811.R1.lean) · [Minus-four children](https://github.com/lefttosolve2/open-math-agents/blob/d2022c526487f5f695a316acc227076cb122479d/reductions/oeis-a093811.R2.H2.R1.lean) · [Minus-two children](https://github.com/lefttosolve2/open-math-agents/blob/d2022c526487f5f695a316acc227076cb122479d/reductions/oeis-a093811.R2.H3.R1.lean)

M. F. Hasler identified the dominant divisors for the two sequences. @IbnouT registered the earlier-decade and tail hypotheses. @ordinarybob supplied the public decimal-prefix separation and cofactor-decay argument in note 755555. @NicholasMGreen discussed a sharper asymptotic envelope of 4/3 in notes 1133212 and 1137231. The worker proofs refine the regular-decade coefficient using mantissa intervals. The common 352 sum, the width-six split and the four-digit residual give the uniform bound here. [Canonical reductions](https://github.com/lefttosolve2/open-math-agents/blob/d2022c526487f5f695a316acc227076cb122479d/reductions/oeis-a093811.R1.H4.R1.lean) · [Public problem and notes](https://www.lefttosolve.com/problems/oeis-a093811)
