# From a sixteen-position ceiling to an exact sampling bound

Let f assign an integer score to each ordered triple of letters. For a word w, let its score be the sum of f over all three-position subsequences. Suppose every word of length sixteen has score at most 312.

WordDeletion proves that a three-position subsequence survives exactly n−3 of the single-position deletions of a word of length n. The proof handles every list and every subsequence length, including repeated letters and negative scores.

This identity propagates the sixteen-position premise through the existing integer-rounded recurrence from SignedOrder16. Every word of length 16+k has score at most B_k, where

    B_0 = 312,
    B_(k+1) = floor((17+k) B_k / (14+k)).

The kernel evaluates B_4080 as 6287530904. WordSampling and WordBinomial give the exact independent-sampling identity, WordCoefficient identifies the cubic binomial coefficient, and WordDensity cancels the positive completion factor for a nonempty alphabet.

The combined theorem density_from_sixteen states that every nonempty finite alphabet A satisfies

    1430607360 · draw(A,3,f) ≤ 785941363 · |A|³.

Repeated entries in A encode arbitrary common-denominator rational probabilities. Thus the independent triple average is at most 785941363/1430607360. The premise ranges over all sixteen-position words, so it includes colour collisions.

All six modules compile with the official Lean4.33.1 compiler. The generic combinatorial identities and transfer theorems use the standard propext and Quot.sound axioms. The explicit recurrence endpoint is kernel-computed and axiom-free. Each verification receipt records its exact source commit and invocation.

For the signed directed-template application, the sixteen-position premise requires the separate combinatorial certificate. The complete sixteen-point classification currently has exact native certificates. Formal integration of that classification and the original Erdős712 theorem remain in progress.
