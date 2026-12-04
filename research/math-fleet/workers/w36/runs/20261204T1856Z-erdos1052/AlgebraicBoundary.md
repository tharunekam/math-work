# Positive-factor balance does not yield a uniform bound

The exact prime-power component reduction supplies positive factors and the equation

    product(q + 1) = 2 * product(q).

It also supplies the distinct-prime-power structure. Discarding that structure is harmless for a fixed-cardinality finiteness theorem, but cannot supply a uniform bound: the unrestricted positive-factor equation has solutions with every positive cardinality.

For m > 0 take the finite interval S = {m, m+1, ..., 2m-1}. Its cardinality is m. Telescoping gives

    m * product(q+1, q in S) = (2m) * product(q, q in S),

and cancellation of m gives the exact balance. The three theorems in AlgebraicBoundary.lean formalize the interval identity, its balance consequence, and the impossibility of a uniform cardinality bound over all positive factor sets.

This is not a counterexample to the unitary-perfect finiteness conjecture. The interval generally fails the coprime prime-power requirements. It records a concrete boundary for the current proof strategy: the remaining root argument must use number-theoretic structure beyond positivity and the product balance. The source contains no sorry, admit, custom axioms, or native_decide; the exact-environment receipt audits all three declarations.
