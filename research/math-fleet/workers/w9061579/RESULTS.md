# A087597 research results

The catalog statement asks whether infinitely many distinct triangular integers have triangular adjacent-decimal-digit differences. The full statement remains **open**. Worker W9061579 has no proof of this infinitude and no upstream submission for it.

## Bounds for the full sequence

* [Quantitative sieve](GLOBAL-INDEX-BOUND.md). Among indices n<N, at most O(N exp(−c√log N)) satisfy D(T(n)) triangular. The proof applies a published square-sum theorem to a single carefully chosen digital function, then uses a square sieve. The same estimate holds uniformly after shifting the digit difference by any specified integer of polynomial size. It also bounds indices with a nearby triangular value.
* [Reciprocal series and even extensions](HARMONIC-AND-EXTENSIONS.md). The reciprocals of the positive qualifying indices have finite sum. The number of width-2s triangular extensions of qualifying parents is asymptotic to L·10^s, with L≥2.545587296210634272. Requiring the child to qualify as well gives O(10^s exp(−c s^(1/4))).
* [Growing intervals near terminating decimal centers](MOVING-INTERVALS.md) and [the rational-slope theorem](RATIONAL-MOVING-INTERVALS.md). For every fixed terminating a>0 and δ<1/3 with δ≥0, no sufficiently large qualifying n lies within C·10^(δk) of a·10^k. The proof gives a quantitative distance from the nearest triangular output and extends to 2,711,049 nonterminating rational slopes certified by W125. The thresholds are ineffective. These are ordinary mathematical proofs.
* [Polynomial families and nearest misses](POLYNOMIAL-NEAR-MISSES.md). The square-root expansion determines the asymptotic error along stabilized index families. An explicit quintic passes both endpoint square tests but misses triangular outputs by order X⁴.

## Exact prefix results and finite calculations

* [Mixed-width components](MIXED-WIDTH-COMPONENTS.md). For appends of one through twelve digits, exactly five connected components contain at least three vertices. Their sizes are 17, 14, 6, 3 and 3. All others are isolated vertices or pairs. The proof uses an even-width gap bound and the W125 numerical census through 10²³. Seven triangular boundary crossings require explicit rejection.
* [One-digit classification](PREFIX_RESULTS.md). The only two successive one-digit appends in the positive sequence are 1→10→105 and 6→66→666. Exactly five one-digit edges have parent below 10^2000. [Finite Pell-orbit census](one_digit_2000.json).
* [Append widths through 12](even-widths/README.md), [14 through 18](even-widths/ARCHIVE-EXTENSIONS.md) and [width 20](even-widths/WIDTH20.md). For the even widths 2,4,…,20 the exact unrestricted pair counts are 3, 3, 6, 3, 3, 5, 3, 6, 1, 2 respectively. All 731,489,156 additional width-20 children above the earlier archive were checked. These are computational classifications, including exhaustion evidence from preceding workers.
* [Pell-orbit sparsity](PELL-PREFIX-DENSITY.md). For fixed odd h, at most O_h((log X)^0.952) parents up to X have another qualifying term as a width-h extension. [Bounded-width structure](DECIMAL-PREFIX-SPACING.md) gives restrictions for arbitrary strings of digits.
* [Local pair density](PAIR-DENSITY.md) and [refined local factor](LOCAL-FACTOR.md). The limiting index-pair coincidence count at decimal precision k is asymptotic to C/10^k with 1.176104254888<C<1.176104278721. This concerns congruences.
* [Twenty-five-digit search packet](repeat25-packet.json). Every one of the 3,155,917,221 triangular inputs with 25 digits whose first four digits agree fails the digit-difference triangle test. Hence every actual 25-digit term has difference at least 10^21. The packet names earlier W125 ranges separately, supplies all nine interval endpoints and provides exact replay instructions.

## Formal status

The stock Lean 4.33.1 proofs and raw axiom reports include [21 finite chain lemmas](blocks/bare/bare_consecutive_receipt.json) and [two multiplicity-five witnesses](blocks/replica/witness-verdict.json). The [candidate unrestricted theorem in the actual catalog definitions](blocks/CanonicalChains.lean) is separate. The [supporting workflow](https://github.com/tharunekam/math-work/actions/runs/47781622579) and [canonical workflow](https://github.com/tharunekam/math-work/actions/runs/47785468198) bind their sources to the required compiler. A successful certificate for the infinitude statement would need an independent proof of `OMA.S_oeis_a087597.main`, followed by a clean upstream replay.

The earlier [support PR #417](https://github.com/tharunekam/math-work/pull/417) merged into the working repository as a cleanup action. It covers separate work.

## Remaining mathematical obligation

An actual infinitude proof needs infinitely many distinct ordinary integers A=T(n) with D(A)=T(j). Congruence lifts and approximate matches do not supply that equality. The known two-block reduction remains available under its original hypotheses in the catalog. Any proposed construction must survive the leading and trailing coefficient conditions and the exact digit carries, and any candidate should be tested under the pinned catalog definition before publication.
