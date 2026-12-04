# Independent review of the mixed-pinning obstruction

Reviewer: fleet child pr_audit, 2026-12-04.

Reviewed file: MixedPinsAnalysis.md, SHA-256 `6f39b54cbf7a51f52836aa598280b563045eddb6dd00bdcbe665fd4e97c70011`.

Scope: the mathematical claims and estimates in Section 3, with the precise distinction between extendable avoiders and exact maximum-order Ramsey-critical graphs. This review is not a Lean certificate.

## Findings

No defect was found in the stated growing-k probabilistic argument.

1. Choosing N by the first binomial mean μ≥k gives μ~k and N~k2^(k/2)/(e√2). The mean λ of monochromatic (k−1)-cliques containing one fixed vertex satisfies λ/μ→e².
2. With r=k−1, two such cliques sharing j vertices require `t(2r−t−1)/2` extra edges, where t=r−j. This gives the stated exact overlap term T_t. For t≤r/2 the geometric base is O(k²2^(−k/4)). For j≤r/2 the comparison with λ gives geometric base O(k2^(−k/4)), and the leading λ factor yields the same overall O(k²2^(−k/4)) sum. Thus Δ_off=O(k³2^(−k/4))=o(1).
3. The binomial ratio used in the second overlap range follows by replacing N−r with N−1 in its numerator, then comparing binomial coefficients of sizes r−j and r−1. Each of the j−1 factors is at most r/(N−r).
4. Janson's coverage exponent after a union bound is e²/2−(log 2)/2≈3.34795. It exceeds the conditioning loss 3 from the stated local-lemma lower bound on the avoidance probability. Thus the claimed e^(−3.2k) unconditional failure bound suffices.
5. The conditional local-lemma estimate is valid because an event depending on a specified collection of edge variables is jointly independent of all bad events using none of those variables. The neighboring-event denominator is bounded by the standard inductive conditional estimate. For one prescribed r-clique the correction factor is 1+o(1), and the expected total r-clique count under avoidance is (2e²+o(1))N.
6. The mixed-codegree and degree concentration failures are doubly exponentially small at fixed 0<theta<1/4. The proportional-size clique Janson estimate also has a geometric overlap base exp(−Ω(k)), sufficient to survive the conditioning loss.
7. The bound M_r≤N exp(sqrt(k)) is eventually strictly less than 2^(k−1). The fair random one-vertex extension union bound therefore proves extendability. These graphs cannot be counterexamples to a claim requiring exact Ramsey-critical order or universal one-vertex Ramsey attainment.

The argument consequently supports the stated obstruction to deducing the proposed entropy compression from clique avoidance, full two-color maximum-clique vertex coverage, degree balance, and a small near-maximum census alone. It does not settle the additional structure of exact Ramsey-critical graphs.
