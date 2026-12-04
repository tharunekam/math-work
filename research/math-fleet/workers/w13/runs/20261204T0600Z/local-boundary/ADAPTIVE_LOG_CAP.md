# Adaptive logarithmic divisor caps

This strengthens the fixed finite-library boundary to test libraries that grow with the endpoint and may depend on the shift. Let `D(n,k)` be any finite set of natural numbers. Retain its positive divisors of `n-k` and pair them with their complementary divisors. Suppose that, above an arbitrary fixed threshold `N`, every selected number is at most

\[
\left\lfloor\log_{16}n\right\rfloor.
\]

Then infinitely many endpoints above both `N` and 24 pass the paired-cardinality bound at **every** shift `0 < k < n`. The libraries and cap need not be monotone or computable. This leaves the actual divisor count unrestricted.

## Elementary construction

Let `P(b)` be the product of all primes at most `b` (the primorial), and define

\[
M(0)=1,\qquad M(b)=P(b)\,M(\lfloor b/2\rfloor)\quad(b>0).
\]

Every positive `d <= b` divides `M(b)`. For `d=1` this is immediate. Otherwise, choose a prime factor `p` of `d`. The prime divides `P(b)`, while `d/p <= b/2`; induction puts the residual quotient into `M(floor(b/2))`. This is a divisibility argument and does not require the two factors to be coprime.

The pinned Mathlib theorem `primorial_le_four_pow` gives `P(b) <= 4^b`. Induction therefore yields

\[
M(b)\le 4^b 16^{\lfloor b/2\rfloor}
 =4^{b+2\lfloor b/2\rfloor}\le4^{2b}=16^b.
\]

For `b>0`, the construction is positive and `b` itself divides it, so

\[
b\le M(b)\le16^b.
\]

At the endpoint `n=M(b)`, monotonicity of the natural logarithm gives

\[
\left\lfloor\log_{16}n\right\rfloor\le b.
\]

This is an upper bound on the logarithm, which is the required direction. Each tested positive divisor is at most `b`, hence divides `n`. It consequently divides `n-k` exactly when it divides `k`. The elementary inequality `2*tau(k) <= k+2` limits the paired divisor cardinality by `k+2`, at every valid shift.

Taking `b=A+N+25` produces a surviving endpoint greater than any prescribed `A`, the cap threshold `N`, and 24. This proves infinitude without asserting strict monotonicity of `M` and without an implicit floor or ceiling adjustment.

## Original base-256 proposal

A draft first used `n=lcm(1,...,b)` and Mathlib's Chebyshev estimate to obtain an upper bound `256^b`. Its direct check timed out after 180 seconds during the large import closure, before giving proof diagnostics. The draft and timeout receipt are preserved explicitly as unverified research history.

The elementary primorial construction above improves the cap from base 256 to base 16 and removes the real-analysis/Chebyshev imports. A formal corollary retains the originally proposed base-256 conclusion using `Nat.log 256 n <= Nat.log 16 n`. No claim depends on the unverified Chebyshev draft.

## Scope

This statement concerns a lower-bound method that counts selected small divisors and their complementary divisors. It does not assert that the actual divisor counts at the constructed endpoints satisfy the Erdős 647 budgets. Divisors above the cap may produce a genuine obstruction. The theorem does not exclude a larger divisor cap, unrestricted adaptive divisors, exact factorization, or another global estimate.

The constructed endpoints are not claimed to satisfy the separately known prime-cofactor necessary conditions. An algorithm with an additional primality or factorization stage can reject them using evidence outside the capped paired-divisor library. The result rules out completeness of the capped paired-count criterion itself, including sums of those same counts, rather than every possible combination of tests.

The file permits the library to depend on both `n` and `k`, and permits arbitrary behavior below a fixed threshold. As every pointwise capped paired count meets its budget at these endpoints, nonnegative weighted sums of those same counts cannot create a budget violation there either. That observation does not constrain sums of the full divisor counts.

## Verification provenance

`AdaptiveDivisorBoundary.lean` contains a standalone copy of the necessary definitions and elementary lemmas from checked `FiniteDivisorBoundary.lean` (SHA-256 `4b02201ba16696fd4f0e59c18c607a0684c754e49215a12d26fadb64c1016f87`), in an isolated `Core` namespace. The copied blocks are byte-attributed in the status record. The entire adaptive source is checked as one unit against pinned Mathlib, so module serialization is not a prerequisite.

The final source SHA-256 is `5a16774ecf7256ca8556a874ea756252be5d77e912332b7d0dbf884821f33a63`. Its matching receipt, `AdaptiveDivisorBoundary.receipt.json` (SHA-256 `1270bdc305a181617f691ebddf469c3e2a450b28e8b8c48e01846acac9cded19`), records strict Lean 4.33.1 compilation with exit zero in 12.352620 seconds, clean stdout, and nine printed axiom closures containing only `propext`, `Classical.choice`, and `Quot.sound`. The source remained unchanged during checking.

These are internal research lemmas; they do not solve or refute the complete canonical Erdős 647 question and are not an upstream full-proof submission.
