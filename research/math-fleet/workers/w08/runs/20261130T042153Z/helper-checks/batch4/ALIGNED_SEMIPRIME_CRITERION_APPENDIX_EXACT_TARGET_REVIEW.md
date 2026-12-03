# Independent review of the aligned semiprime iff appendix

**PASS for the frozen mathematical statement and source body. This is not a compilation verdict or a final assembled-source review.**

Reviewed source: `crt-analysis/continuation-0407/AlignedSemiprimeCriterion.append.draft.lean`, SHA256 `5334bc9b38fc6919fd2cb7163ae67eab18fffb34346546a137a0f5838bf60737`, 10,136 bytes and 228 lines. No source bytes were changed.

## Statement and scope

The final theorem assumes width at least 19, a positive complete window, the actual reduced-factorial alignment, full small-prime payment, and one fixed pair of distinct primes larger than the width for each normalized term. Under those assumptions, complete window divisibility is equivalent to the necessary ratio bound and the two exact cofactor-remainder payment tests for every pair. It does not construct those factorizations or their common endpoint.

The small-prime payment hypothesis remains explicit. The wrapper uses the actual alignment only to derive prime-power depth; it never substitutes depth for the stronger registered R4 payment theorem. Non-strict remainder thresholds match the local Lean classification exactly and are mathematically equivalent to strict thresholds here because the relevant primes are odd.

## Necessity

For each c, the index c−1 lies in the descending product. The term therefore divides the window. Its displayed factorization gives divisibility by p(c) and q(c), and whole-window divisibility transfers both prime divisors to the central binomial coefficient. The prime-power valuation criterion then gives both valuations at least one. The finite-product membership and valuation APIs used here already occur in the actual kernel-checked CompactCounterexample source.

If q(c) reached 2*c*p(c), the ratio-boundary theorem would give zero valuation at q(c), contradicting this payment. Once the strict ratio is established, alignment depth gives 4*L²<p(c), hence 4*c²<p(c). The exact local classification now yields precisely the two residue tests. The size deduction is applied after the ratio hypothesis and is not circular.

## Sufficiency

Depth and the assumed ratio again supply the size condition, so each residue pair gives both local prime payments. For a prime r>L, the coefficient c has zero r-valuation, and the two distinct component primes cost zero or one. Thus every window term is locally paid. A prime at least L can divide at most one positive term in the length-L window; the finite valuation sum therefore equals at most that one local cost. The first two helpers implementing this step are byte-identical to the 1,717-byte slice of the already kernel-checked BalancedSemiprimeWindow appendix.

Explicit small-prime payment handles r≤L. Nonprime arguments have zero factorization. The final divisibility criterion is used with proofs that the window and central binomial coefficient are nonzero. Both endpoint indices, c=1 and c=L, are handled correctly.

## Remaining verification

The appendix contains two public declarations but only the final actual-alignment theorem is planned as the selected new claim. Its final source must bind the successful immutable ratio, exact-valuation and height dependencies, include one explicit named guard, and pass the pinned compiler plus actual axiom audit. Those final assembly and compiler checks are outside this preliminary review.
