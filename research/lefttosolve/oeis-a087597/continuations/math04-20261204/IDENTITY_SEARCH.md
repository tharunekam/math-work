# A087597: inverse constructions and exact research handoff

**The original infinitude conjecture is still open.** This continuation has no new Lean run, official checker verdict, publisher-ready proof, or canonical submission. Its results are ordinary mathematical arguments and exact integer computations, with independent reviews of the stated scopes.

The earlier 50-file checkpoint was merged as [math-work PR 83](https://github.com/tharunekam/math-work/pull/83), at commit `617a4bbfae037958e95c944565257f550f455893`. All 50 packet files matched at the actual merge, and all 1,053 other base files were preserved. The [merge receipt](research-publication-receipt.json) records this research integration. It is not an upstream acceptance of A087597.

## Exact mathematical objective

Let \(T_n=n(n+1)/2\), and let \(D(m)\) concatenate the absolute differences of adjacent decimal digits of \(m\). The registered root asks for infinitely many \(m\) such that both \(m\) and \(D(m)\) are triangular. For example, \(171=T_{18}\) and \(D(171)=66=T_{11}\). The [source intake](source-intake.md) identifies the root and the historical W07 work. The two historical Lean helpers in the earlier packet do not prove this infinitude statement.

## Construct from the output

The surviving polynomial approach uses input index \(P(10^k)/3\), where \(P\) is an integer polynomial and \(3\mid P(1)\). In the separated plateau case, the output has an eventual polynomial \(Q\) of degree below \(2\deg P\). An infinite subsequence of triangular outputs then requires a polynomial-square discriminant. The reviewed coefficient argument shows that its triangular output index can be taken to be an integer polynomial \(S\).

The [inverse construction](pell/inverse-output-construction.md) fixes \(S\), sets \(B=5(S^2+S)\), and reconstructs every possible signed digit path of the input. Within this scope it checks every integer coefficient of \(P\) without imposing an external coefficient cutoff. The [independent review](independent/inverse-output-review.md) verified the proof and generic program, including 11,100 short digit-inversion comparisons and 79 ordinary-decimal forward/inverse cases. These 79 cases test inversion; they are not new simultaneous triangular examples.

Nonnegative coefficients of \(B\) do not require nonnegative coefficients of \(S\). The signed example \(S=1+2X-X^2+2X^3+X^4\) was included. The recorded positive box contains 126,294 output polynomials; the separate signed box contains 389,280, of which 11,557 have nonnegative \(B\). Neither box produced an identity. These finite boxes do not exhaust the possible outputs.

## Reviewed reductions and completed cubic searches

The [coefficient review](independent/polynomial-coefficient-review.md) verifies necessary parity and modulo-five conditions, and reduces a two-positive-exponent numerator to the cubic shape under its explicit plateau-degree assumption. The remaining centered input root has the form \(R=r_0+r_1X+r_3X^3\), and its output index is \(S=s_0+s_1X+s_2X^2\).

For a valid signed decimal difference word, write \(E\) for its signed value and \(B\) for its unsigned value. The sharp inequality \(|E|\le B\le19|E|\) is proved in the [digit-ratio review](independent/digit-ratio-review.md). It supplies effective coefficient bounds without assuming the signs of the input coefficients.

| Search | What is fixed | What is covered without an arbitrary cutoff | Observed result |
|---|---|---|---|
| Primitive cubic | Each \(s_0\) in 0–2000 | Both nonconstant output coefficients, every input coefficient and leading decimal shift, up to decimal substitution | 287,464 normalized profiles; 441 unsigned paths; no identity |
| Historical terminal indices | 112 distinct output indices from 124 verified W07 seeds | The same complete cubic construction for each fixed terminal | Six terminals admitted low states; no identity |
| Cubic with fixed leading output | Each \(s_2\) in 1–600; previously uncovered \(s_0\ge2001\) | Every \(s_1\) and terminal \(s_0\) for that \(s_2\), with all admissible input coefficients | 3,739,928 congruence candidates; 84,940 unsigned paths; no identity |
| Quartic with fixed leading output | Each leading cubic-output coefficient in 1–6 | Every remaining coefficient in the quartic plateau shape | 1,871,364 linear candidates; 37,938 positive odd terminal-root occurrences; no identity |

The [primitive cubic review](independent/primitive-cubic-review.md) independently reproduced both fixed-terminal receipts. The [fixed-leading review](independent/cubic-leading-review.md) independently reproduced its full complementary computation. Together these results cover the stated cubic intervals, while leaving unbounded terminals and leading coefficients outside them. The [quartic review](independent/quartic-leading-review.md) verifies its distinct coefficient bound and reproduces all six leading cells. These results do not exclude all cubic families or all polynomial families.

The earlier higher-degree endpoint experiments are retained with their exact parameter scopes. Their mathematical reconstruction is described in the inverse note; their specialized implementations were outside the generic program's independent code review. The current constructive work has moved to quartic and quintic input roots, with separate coefficient reconstruction rather than a larger arbitrary input box.

## Variable-width construction

The [odd-width lift](fresh-positive/variable-width-lift.md) preserves triangular input and the old digit-difference suffix and has a square leading discriminant term. Its [independent review](independent/variable-width-review.md) verifies these facts and the two subsequent digit cuts. The asymptotic argument rules out only the two unmixed congruence branches on a putative unbounded iteration; mixed choices of signs at two and five, and singular roots at five, remain outside that exclusion.

All 124 historical seeds were recovered with their original W07 manifest hashes and rechecked by integer arithmetic. Among their 140 signed moves from odd-width sources, the sole successful move is \(6\to666\), and neither continuation from 666 succeeds. There is no closed infinite orbit in those tests.

## Continuation obligation

A full solution still needs an explicit unbounded family or a different proof of infinitude. The next constructive obligation is an exact quartic or quintic identity, or a positively closed variable rule. A proposed identity must be proved for its entire parameter range, then matched to the current canonical statement, formalized in Lean, checked by the official checker, and independently reviewed at the same source digest before publication. Neither a finite collection of new terms nor a proof excluding one construction satisfies that obligation.

The [identity manifest](identity-search-manifest.json) records the exact added files and their hashes. The earlier checkpoint and its independent 49-file packet review retain their original bytes and scope. No publisher-ready marker is present.
