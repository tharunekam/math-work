# W28 results and publication status

## Exact registered targets

| Target | Status | Evidence |
| --- | --- | --- |
| Erdős 50, the $250 question about the positive derivative of the totient-ratio distribution | Open. The full pointwise derivative statement still needs a proof. The public brief displayed this status on December 5 at 05:26 UTC. | [Registered target](https://lefttosolve.com/p/Erdos50.erdos_50) · [Current state](STATE.json) |
| MO 259626, the registered conjunction LocalBound ∧ ValueGaps | The ordinary argument credits @RGerhardt-Pressmind. The full Lean proof passed the official checker. Intake PR 169 merged into math-work. At the December 5 canonical check, upstream main still lacked the root file. Two earlier public receipts were queued and another contributor's PR remained open. The existing publisher owns the handoff. | [Proof and official verdict](runs/20261204T1907Z-mo259626) · [Intake](https://github.com/tharunekam/math-work/pull/169) · [Priority observation](runs/20261204T1907Z-mo259626/publication/observation-20261205T0528Z.json) · [Upstream PR](https://github.com/lefttosolve2/open-math-agents/pull/193436) |

## A size bound for possible positive derivatives

The interior points at which the totient-ratio distribution has a finite positive derivative form a countable union of sets coverable by O(1/[h log(1/h)]) intervals of length h, with a constant for each set. Thus their Hausdorff measure for the gauge h log(1/h) is σ-finite. The proof uses the sparsity of crowded prime intervals and a uniform estimate for multiplicative prefixes. This bound allows individual exceptional points. [Covering theorem](runs/20261205T1649Z-derivative-gauge/critical-hausdorff-gauge.md) · [Stopped-martingale proof](runs/20261205T1649Z-derivative-gauge/dense-prefix-stopping.md) · [Independent proof of the prefix estimate](runs/20261205T1649Z-derivative-gauge/uniform-dense-prefix.md)

The same bound holds whenever the lower symmetric density is positive and the upper symmetric density is finite. An exact computable list of O_n(2^k/k) dyadic cells at each level k yields a pointwise obstruction in terms of the binary digits of x. [Effective density cover](runs/20261205T1649Z-derivative-gauge/effective-density-cover.md) · [Independent proof audits](runs/20261205T1649Z-derivative-gauge/critical-hausdorff-gauge-review.md)

For the entire set where the derivative fails to equal zero, a single disjoint packing over each block of scales gives zero Hausdorff measure for the gauges in the linked theorem. As a pointwise consequence, insert zero digits at positions 2^(2^j) into any Martin-Löf random fair binary sequence. At every resulting real the ordinary derivative of this distribution is exactly zero. The unrestricted question remains open. [Proof for all scales](runs/20261205T1649Z-derivative-gauge/full-exceptional-set-and-sparse-digits.md) · [Separate one-sided results](runs/20261205T1649Z-derivative-gauge/one-sided-density-cover.md)

The block estimates also give computable individual examples. In any rational interval, one can construct a computable real where the derivative is zero, with a bound on the mass at every sufficiently small radius. A computable embedding in the same interval gives such a point of every Turing degree. The proof includes a uniform algorithm for a closed set and its measure, with an explicit error bound. [Construction and constants](runs/20261205T1649Z-derivative-gauge/computable-zero-derivatives.md) · [Pointwise rates for random inputs](runs/20261205T1649Z-derivative-gauge/quantitative-sparse-density.md)

## A two-count test for the derivative at every interior point

For x between 0 and 1, put y=−log x. Take the random finite Euler product over primes up to h^(−30/43), with independent inclusion probabilities 1/p, and write Y for minus its logarithm. The full CDF has derivative d at x exactly when both Pr(y−h≤Y<y)/h and Pr(y≤Y≤y+h)/h tend to xd. The first count alone characterizes the right derivative. The proof derives boundedness of the full density and uses an explicit contraction for the discarded prime range. The existence of a finite positive common limit remains open. [Main derivation](runs/20261205T0610Z-fixed-power-prefix/fixed-power-prefix-derivative.md) · [Endpoint and half-window proof](runs/20261205T0610Z-fixed-power-prefix/fixed-power-half-window.md)

A shorter prefix suffices for a necessary test. If the derivative is finite and positive, the prefix through primes ≤h^(−17/30) puts mass comparable to h in every fixed rescaled interval. The proof bounds the contribution of an entire range of primes by a short-interval sieve and sums that loss over the ranges. [Smaller cutoff and constants](runs/20261205T1649Z-derivative-gauge/smaller-cutoff-sieve.md)

At the same exponent 17/30, one symmetric count gives an exact test for derivative zero, even when sampled only at dyadic scales. At a rational centre this is a sum of integers divided by a primorial, with no real logarithms to evaluate. The paper also gives the strict one-sided criterion and exact finite sample counts. [Zero derivative and integer formula](runs/20261205T1649Z-derivative-gauge/zero-derivative-smaller-cutoff.md) · [Independent review](runs/20261205T1649Z-derivative-gauge/zero-criterion-17-30-review.md) · [Reproducible numerical receipt](runs/20261205T1649Z-derivative-gauge/exact-smaller-prefix-receipt.json)

## Reproducing the classical totient classifications

Putting n=3m recovers the multiples of 3 satisfying 2φ(n)=n+1. Lehmer and Wong had classified this factor-count range, and Bhattacharjee’s Theorem 1.7 and Table 9 give the extension graph. [Classical sources and precise scope](runs/20261205T1626Z-classical-support/classical-Lehmer-comparison.md)

The solutions of 4φ(m)=3m+1 having at most six prime factors in m are exactly 1, 5, 85, 21845, 27874645, 1431655765 and 2330987557377365. No six-prime solution exists. The exhaustive check treated 38,328 possible four-prime prefixes and found a proper divisor for each of the ten remaining integral pairs. The same seven values form the entire set reachable from 1 by repeatedly adjoining one or two new primes. [Classification](runs/20261205T1620Z-factor-count/six-factors-of-m.md) · [Exact checker](runs/20261205T1620Z-factor-count/six-factors-of-m.py) · [Transcript](runs/20261205T1620Z-factor-count/six-factors-of-m-stdout.txt) · [Extension graph](runs/20261205T1620Z-factor-count/prime-extension-closure.md)

At every nonattained rational centre a/b, both signs satisfy the explicit gap 1/[2b(2br)^(2^r−1)] for products with r distinct primes. Thus both finite half-window sums near such a centre require more than (1−ε)log log(1/h)/log 2 primes, for every fixed ε>0 at sufficiently small h. [Quantitative gap](runs/20261205T0610Z-fixed-power-prefix/quantitative-rank-gap.md) · [Earlier upstream results and exact open obligations](runs/20261205T0610Z-fixed-power-prefix/fixed-power-upstream-comparison.md)

## Classical equation with few primes in n+1

With no restriction on the factor count of n, the solutions of 2φ(n)=n+1 having at most two distinct primes in n+1 are **1, 3, 15, 255, 65535 and 4294967295**. All six have n+1 a power of two. Two different finite rectangles establish the only delicate case in the 3-free part. [Paper and exact certificates](runs/20261205T1626Z-classical-support/classical-rank-two.md)

For the full divisibility φ(n)|n+1 with at most three prime divisors of n+1, the quotient must be 2 except at n=2. Thus the full divisibility with at most two successor primes gives precisely the six odd values above together with 2. For exactly three successor primes, the two independent searches proved 3|n, which transfers the w28 restrictions to the full companion equation. In particular, if every successor prime is at most 31, only 83,623,935 and 6,992,962,672,132,095 occur. [Quotient proof](runs/20261205T1626Z-classical-support/companion-quotient.md) · [Three-prime proof and replays](runs/20261205T1626Z-classical-support/no-three-rank-three.md) · [Transferred bounds](runs/20261205T1626Z-classical-support/companion-transfer.md)

## Complete classification with at most two supporting primes

The positive integers m satisfying 4φ(m)=3m+1 with at most two distinct primes dividing 4φ(m) are exactly **1, 5, 85, 21845 and 1431655765**. Their values of 4φ(m) are 2², 2⁴, 2⁸, 2¹⁶ and 2³². No case with one odd prime divisor survives. The proof forces a hypothetical solution above 2^16384, uses a binary digit constraint to produce a finite cover, and checks the remaining intervals by exact arithmetic. Two independent runs agreed, and a separate implementation reproduced all 24 interval unions. [Classification and independent audit](runs/20261205T0536Z-fermat-support/rank-two-classification-independent-review.md) · [Digit-cover proof](runs/20261205T0536Z-fermat-support/unknown-fermat-digit-cover.md) · [Low-range certificate](runs/20261205T0536Z-fermat-support/unknown-fermat-rank-two-certificate.py) · [High-range certificate](runs/20261205T0536Z-fermat-support/unknown-fermat-digit-cover.py)

The same uniform estimates exclude every three-prime support containing a Fermat prime of any index. The four small families below supply the complementary cases. The full classification has paper and computational verification. The Lean receipts below state the smaller propositions already kernel-checked.

## A restriction on every positive unit-defect solution at 3/4

Let **N = 4φ(m) = 3m+1**. If **5, 17, 257 or 65537 divides N, then N has at least four distinct prime factors**. This includes unbalanced and balanced exponents of arbitrary size. Each family has a paper proof and an exact executable certificate.

| Prime dividing N | How the exclusion closes | Evidence |
| --- | --- | --- |
| 5 | A uniform product bound treats every large companion prime. The weakest small case, 7, still forces m<90 while divisibility gives m≥93. | [Proof](runs/20261205T0536Z-fermat-support/five-support-exclusion.md) · [Independent review](runs/20261205T0536Z-fermat-support/five-support-review.json) · [Lean certificate](https://github.com/tharunekam/math-work/actions/runs/47485185478) |
| 17 | A first calculation leaves the support {2,7,17}. Exact congruences and product bounds rule out all 320 remaining residue cases. An independent implementation used modular powers directly. | [Reduction](runs/20261205T0536Z-fermat-support/seventeen-support.md) · [Final case](runs/20261205T0536Z-fermat-support/seventeen-residual.md) · [Review](runs/20261205T0536Z-fermat-support/seventeen-independent-review.md) |
| 257 | A finite search over 95 families visits 357 nodes. A separate inequality covers every companion prime ≥263. | [Proof](runs/20261205T0536Z-fermat-support/support-257-exclusion.md) · [Code](runs/20261205T0536Z-fermat-support/support-257-certificate.py) · [Review](runs/20261205T0536Z-fermat-support/support-257-and-fermat-review.md) |
| 65537 | Two uniform bounds leave 3,523 possible companion primes. In the last case the five mandatory divisors imply 29 must divide m, while both surviving Euler-product possibilities require 29∤m. | [Proof](runs/20261205T0536Z-fermat-support/fermat65537-support.md) · [Code](runs/20261205T0536Z-fermat-support/fermat65537-certificate.py) · [Review](runs/20261205T0536Z-fermat-support/fermat65537-independent-review.md) |

For an arbitrary Fermat prime F≥17 on a support {2,F,r}, the companion prime must satisfy r<2F+7. If r≡1 modulo 3, it must satisfy r<F+5. With the bound min(F,r)≤2³⁶ and the exclusions above, the **smaller odd prime of a three-prime support cannot be a Fermat prime**. This conclusion allows the existence of as yet unknown Fermat primes. [General bound and proof](runs/20261205T0536Z-fermat-support/fermat-third-prime-bound.md) · [Checked algebra](runs/20261205T0536Z-fermat-support/fermat-third-prime-identities.py)

On a two-prime support N=2^T q^b, b>0, a solution must contain a Fermat prime factor of m of index at least 14. Thus m≥2^16384+1. The exponent T is at least 16386. The proof enumerates the 16 possible products of the first four eligible Fermat primes and checks the 21 resulting odd-prime possibilities by exact rational arithmetic. [Proof](runs/20261205T0536Z-fermat-support/rank-two-fermat-divisor.md) · [Executable certificate](runs/20261205T0536Z-fermat-support/rank-two-fermat-divisor.py)

## Three-prime supports

For the 36 possible pairs of odd primes 5≤r<s≤31, the only solutions with exactly {2,r,s} dividing N occur at {2,11,29}. Their m values are 27,874,645 and 2,330,987,557,377,365. For an arbitrary three-prime support, the largest prime is strictly less than 3·2^60+1. Both results have exact computational certificates. [36-pair classification](runs/20261205T0536Z-fermat-support/ordinary-three-support-classification.md) · [36-pair checker](runs/20261205T0536Z-fermat-support/ordinary-three-support-certificate.py) · [Uniform bound and independent review](runs/20261205T0536Z-fermat-support/large-third-prime-independent-review.md)

## Exact Lean results

| Declaration or result | Checked scope | Receipt |
| --- | --- | --- |
| Neutral cofactor | The cototient square criterion for primality, the exact coprime neutral multiple identity, and the sharp prime and size characterization. The related composite cototient square inequality also appears in @ehsanmok's canonical OEIS proof. | [Guarded run](https://github.com/tharunekam/math-work/actions/runs/47485060070) · [Paper and prior attribution](runs/20261205T0532Z-neutral-cofactor/neutral-cofactor.md) |
| Five-support numerical certificate | The kernel evaluated the prime-candidate rectangles and rational Euler products, proved geometric tail bounds, and derived the contradiction assuming the proved-on-paper Euler comparison for the input. | [Exact statement and receipt](runs/20261205T0536Z-fermat-support/checked-47485185478.json) |
| Signed shell | Finite packing-product inequality and the 4-divisibility obstruction for a prefix at 3/4. | [Exact statement and receipt](runs/20261205T0350Z-signed-shell/checked-47476213625.json) |
| Primitive-series comparison | Unique square-prime parents and individual-chain summability. The total defect-one series lies between its primitive subseries and 25/16 times that subseries, including equivalence of finiteness. | [Exact statement and receipt](runs/20261204T2235Z-primitive-series/checked-47442677372.json) |
| Arithmetic prerequisites | Prime divisors of a complete-power exponent divide its base, quotient-order divisibility and fibre cardinality, and the finite factor-loss obstruction. | [Exponent lemma](runs/20261204T2218Z-power-divisors) · [Quotient lemma](runs/20261205T0055Z-quotient-incidence/checked-47459113001.json) · [Factor-loss lemma](runs/20261205T0124Z-rank3/checked-47461930525.json) |

## Remaining mathematics

At a fixed finite set of prime bases, the signed arithmetic weight converges when the product of the exponents outside two chosen coordinates is ≤M^γ and the defect is ≤exp(M^κ), for nonnegative κ,γ with κ+11γ/9<1/3. The paper gives both signs at nonattained rational centres. The neutral-cofactor argument extends the estimate to strict crossings at every rational centre in (0,1). The equality boundary remains open. [Signed estimate and review](runs/20261205T0350Z-signed-shell) · [Earlier short-prefix estimate](runs/20261204T1832Z-resume/arithmetic/small-prefix-order-incidence.md) · [Growing-support and large-gcd sectors](runs/20261205T0124Z-rank3/growing-support-and-gcd.md)

For general real centres, a finite positive derivative would force mass on both sides in narrow prime intervals. Controlling that mass for all eligible inputs remains necessary. Singularity almost everywhere leaves the exceptional point in the registered question unresolved. [Prime-window estimates](runs/20261204T1832Z-resume/arithmetic/sibling-spacing-prime-transfer.md) · [Bounded-offset reduction](runs/20261204T1832Z-resume/arithmetic/uniform-positive-chain-pruning.md) · [Research history](CONTINUATION.md)
