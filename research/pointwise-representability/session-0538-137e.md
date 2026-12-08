# Handoff for Sun's OEIS A308734 conjecture

Session `sess-20261208-0538-137e` worked on `base_nine_retarget` and `pointwise_representability`. The first is proved. The canonical pointwise obligation is still open.

## Exact remaining statement

For every natural n>1 with 4∤n, find natural a,b,c,d,x,y satisfying

$$
 n=(2^a3^b)^2+(2^c5^d)^2+x^2+y^2.
$$

H2 assumes that every size-feasible choice of a,b,c,d leaves a remainder with an odd valuation at a prime 3 modulo 4. With the two-square criterion this is the negation of the desired representation. A zero remainder is an immediate witness. The reduction and its already accepted H1 are linked in [remaining-H2.md](remaining-H2.md). No witness covering all inputs and no counterexample is known from this work.

## Results to reuse

* [Base-nine retarget](../../lemmas/SunBaseNineStep.lean) and [receipt](../../verification/pointwise-representability/base-nine-retarget.json). Both exponent orders and the stationary prime-11 case checked on Lean 4.33.1.
* [Exact extremal slack](../../lemmas/SunGapEndpoint.lean) and [receipt](../../verification/pointwise-representability/sharp-endpoint.json). With F(n) the maximum feasible primitive offset, 100F(n)>41n for n≥2. On represented n≡7 mod 8 the relative slack (n−F(n))/n approaches 59/100 from below to arbitrary precision. Thus some represented inputs force the free squares to account for nearly 59% of the input.
* [Exact least offset](../../lemmas/SunLeastNormOffset.lean) and [receipt](../../verification/pointwise-representability/least-successful-offset.json). For every primitive T and cutoff B there is a represented n>B, n≡7 mod 8, with n−T a norm and n−S a nonnorm for all integers 0≤S<T. The [construction](least-successful-offset/README.md) and data include concrete witnesses.
* [Primitive terminal theorems](../../lemmas/SunPrimitiveTerminals.lean) and [six-signature receipt](../../verification/pointwise-representability/primitive-terminals.json). At n≡7 mod 8 divisible by M=3,129,357, the first failing actual gaps at the three shapes (1,1), (4,1), (1,4) are 6,077, 5,546 and 16,274. All smaller feasible offsets of the indicated shape work. Each failure concerns a specified pair.
* [Winning class, across all M classes](primitive-terminals/README.md), [independent census](independent-review/README.md) and [integer certificate](primitive-terminals/winning-certificate/README.md). The unique maximal first failing actual gap is 14,818 for n≡1,783,397 mod M and n≡7 mod 8. All three winning-class interval implications now have a [full stock kernel receipt](primitive-terminals/compact-winning-window/receipt.json). The runner-up is 13,301. [SunOptimalEndpoints](../../lemmas/SunOptimalEndpoints.lean) proves infinite families attaining a failed pair at 14,818 and a successful pair at 8,698.
* [Parity-compatible sieve](parity-compatible-sieve/README.md) and [6t² receipt](../../verification/pointwise-representability/parity-sieve.json). For 4∤n and n>8·9^(43t+1), at least 6t² distinct positive remainders are 1 mod 4 and pass every inert-prime test through 59. When n≢1 mod 3, all nine columns per block survive at 3, increasing the count to [27t² with independent kernel replay](../../verification/pointwise-representability/parity-twenty-seven.json).
* [Two obstructing primes](../../lemmas/SunInertOffsetObstructions.lean) and [receipt](../../verification/pointwise-representability/inert-offset-obstructions.json). An odd inert valuation in a normalized R≡1 mod 4 forces two distinct such primes, neither dividing the input. A smaller p satisfies p(p+4)≤R. The statement records the precise offset equation.

## Remaining analytic issue

A counterexample to the fixed-window strategy follows by assigning a different inert prime to each offset in any fixed finite set and using CRT. Increasing the window with the given n is essential. The signed-divisor sum in [remaining-H2.md](remaining-H2.md) is a sufficient pointwise estimate; no cancellation estimate at a fixed n is available here. Every representation on the sharp geometric sequence still has to test large remainders for inert primes. Existence of many local survivors, and success conditional on having an offset near the input in a particular congruence class, are each insufficient for H2.

## Maintenance

The second Phase-1 audit compared upstream through `29bbc75a258897458ffe4845d25150294293815c`. None of 75 audited submission paths changed. All 29 open authored PRs retained their initial heads and the fork had no open PRs. Two old workflow startup failures had zero jobs. GitHub's mergeability field was null for all 29. This session opened no upstream PR for the root or the helpers.

## Verification in progress

The [Windows stock-kernel run](https://github.com/tharunekam/math-work/actions/runs/48006737622) is replaying the three concrete winning-class certificates, the parity refinement, and the prescribed least-offset theorem. The [Ubuntu Mathlib run](https://github.com/tharunekam/math-work/actions/runs/48007873089) checks the cold-build candidate against the exact upstream pin. The universal H2 claim is open for other sessions. This session owns the narrower verification follow-up until the checker results have been recorded.
